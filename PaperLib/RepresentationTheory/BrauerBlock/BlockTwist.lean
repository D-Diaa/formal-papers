module

public import PaperLib.RepresentationTheory.BrauerBlock.LinearBrauerTwist
public import PaperLib.RepresentationTheory.BrauerBlock.OrdinaryBlockKernel

import PaperLib.RepresentationTheory.CharacterTable.LinearDegree
import Mathlib.NumberTheory.Padics.RingHoms
import TauCeti.Algebra.MonoidAlgebra.Basis
import TauCeti.RepresentationTheory.OfModule

/-!
# Linear Character Twisting of Modular Blocks and Principal-Block Twist Equivalence

For $\chi : G \to^* k^\times$, $\tau_\chi = \mathrm{charTwist}(\chi^{-1})$ intertwines module
twisting with `MonoidAlgebra.BelongsToBlock`, preserves centers and block idempotents, and induces
actions of $G \to^* k^\times$ and `TauCeti.LinearBrauerChar` on blocks. Over $(K, R, F)$,
`MonoidAlgebra.centralLift` commutes with twisting, character permutations yield $\mathrm{IBr}$ and
$\mathrm{Irr}$ block bijections preserving projective characters, pairings, and Cartan/decomposition
matrices, and any block containing a degree-$1$ character equals $\lambda \cdot B_0 \simeq B_0$.

## Main declarations

* `MonoidAlgebra.blockTwist`, `MonoidAlgebra.instMulActionBlockIdempotent`,
  `TauCeti.LinearBrauerChar.instMulActionBlockIdempotent`, `MonoidAlgebra.blockTwistCornerAlgEquiv`,
  `MonoidAlgebra.centralLift_blockTwist`, `TauCeti.smulBlockSimpleIndexEquiv`,
  `TauCeti.cartanMatrix_smulSimpleIndexEquiv`, `TauCeti.smulBlockOrdinaryIndexEquiv`,
  `TauCeti.decompositionMatrix_smulOrdinaryIndexEquiv_smulSimpleIndexEquiv`
* `TauCeti.exists_isBlockIdempotent_forall_brauerCharacter_one_eq_one_iff`,
  `TauCeti.exists_isBlockIdempotent_forall_ordinary_character_one_eq_one_iff`,
  `TauCeti.triadic_cyclicTwo_blockTwist_principalBlockIdempotent_witness`
-/
public section
open CategoryTheory MonoidAlgebra MonoidalCategory
open scoped MonoidAlgebra TensorProduct ModuleCat.Algebra
universe u v w
/-! ### 1. Block-Twisting Automorphism, Block Actions, and Henselian `centralLift` Compatibility -/
namespace MonoidAlgebra
section BlockTwistSemiring
variable {k : Type u} {G : Type v} [CommSemiring k] [Monoid G]
/-- **Block-twisting $k$-algebra automorphism** $\tau_\chi = \mathrm{charTwist}(\chi^{-1})$. -/
noncomputable def blockTwist (χ : G →* kˣ) : k[G] ≃ₐ[k] k[G] := charTwist χ⁻¹

theorem blockTwist_def (χ : G →* kˣ) : blockTwist χ = charTwist χ⁻¹ := (rfl)

@[simp, grind =] theorem blockTwist_single (χ : G →* kˣ) (g : G) (a : k) : blockTwist χ (single g a)
    = single g (((χ g)⁻¹ : kˣ) * a) := by rw [blockTwist_def, charTwist_single, MonoidHom.inv_apply]

/-- On basis elements `single g 1`, `blockTwist χ` multiplies by `(χ g)⁻¹`. -/
theorem blockTwist_single_one (χ : G →* kˣ) (g : G) : blockTwist χ (single g (1 : k)) = single g
    (((χ g)⁻¹ : kˣ) : k) := by rw [blockTwist_single, mul_one]

@[simp, grind =] theorem coeff_blockTwist (χ : G →* kˣ) (x : k[G]) (g : G) : (blockTwist χ x).coeff
    g = ((χ g)⁻¹ : kˣ) * x.coeff g := by rw [blockTwist_def, coeff_charTwist, MonoidHom.inv_apply]

@[simp, grind =] theorem blockTwist_one : blockTwist (1 : G →* kˣ) = AlgEquiv.refl := by
  rw [blockTwist_def, show (1 : G →* kˣ)⁻¹ = 1 from MonoidHom.ext fun _ ↦ inv_one, charTwist_one]

@[simp, grind =] theorem blockTwist_blockTwist (χ₁ χ₂ : G →* kˣ) (x : k[G]) : blockTwist χ₁
    (blockTwist χ₂ x) = blockTwist (χ₁ * χ₂) x := by
  rw [blockTwist_def, blockTwist_def, blockTwist_def, charTwist_charTwist,
    show (χ₁ * χ₂)⁻¹ = χ₁⁻¹ * χ₂⁻¹ from MonoidHom.ext fun _ ↦ mul_inv _ _]

/-- Left-action composition law $\tau_{\chi_1 \chi_2}(x) = \tau_{\chi_1}(\tau_{\chi_2}(x))$. -/
theorem blockTwist_mul (χ₁ χ₂ : G →* kˣ) (x : k[G]) : blockTwist (χ₁ * χ₂) x = blockTwist χ₁
    (blockTwist χ₂ x) := (blockTwist_blockTwist χ₁ χ₂ x).symm

@[simp, grind =] theorem blockTwist_symm (χ : G →* kˣ) : (blockTwist χ).symm = blockTwist χ⁻¹ := by
  rw [blockTwist_def, blockTwist_def, charTwist_symm]

@[simp, grind =] theorem charTwist_blockTwist (χ : G →* kˣ) (x : k[G]) : charTwist χ (blockTwist χ
    x) = x := by
  rw [blockTwist_def, charTwist_charTwist, (mul_inv_cancel χ : χ * χ⁻¹ = 1), charTwist_one]; rfl

@[simp, grind =] theorem blockTwist_charTwist (χ : G →* kˣ) (x : k[G]) : blockTwist χ (charTwist χ
    x) = x := by
  rw [blockTwist_def, charTwist_charTwist, (inv_mul_cancel χ : χ⁻¹ * χ = 1), charTwist_one]; rfl

/-- When $\chi^2 = 1$, `blockTwist χ` is involutive. -/
theorem blockTwist_involutive {χ : G →* kˣ} (hχ : χ * χ = 1) : Function.Involutive (blockTwist χ) :=
  fun x ↦ by rw [blockTwist_blockTwist, hχ, blockTwist_one, AlgEquiv.coe_refl, id_eq]

@[simp, grind =] theorem asAlgebraHom_charTwist_blockTwist {V : Type w} [AddCommMonoid V] [Module k
    V] (χ : G →* kˣ) (ρ : Representation k G V) (b : k[G]) : (Representation.charTwist χ
    ρ).asAlgebraHom (blockTwist χ b) = ρ.asAlgebraHom b := by
  rw [Representation.asAlgebraHom_charTwist, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    charTwist_blockTwist]

@[simp] theorem blockTwist_mem_center_iff (χ : G →* kˣ) {z : k[G]} : blockTwist χ z ∈
    Subalgebra.center k k[G] ↔ z ∈ Subalgebra.center k k[G] := by
  simp only [Subalgebra.mem_center_iff]
  refine ⟨fun h y ↦ (blockTwist χ).injective (by rw [map_mul, map_mul, ← h (blockTwist χ y)]),
    fun h y ↦ ?_⟩
  simpa only [map_mul, AlgEquiv.apply_symm_apply] using
    congrArg (blockTwist χ) (h ((blockTwist χ).symm y))

/-- **Corner $k$-algebra isomorphism** between `hb.Corner` and `hχb.Corner` via `blockTwist χ`. -/
noncomputable def blockTwistCornerAlgEquiv (χ : G →* kˣ) {b : k[G]} (hb : IsIdempotentElem b) (hχb :
    IsIdempotentElem (blockTwist χ b)) : hb.Corner ≃ₐ[k] hχb.Corner :=
  { hb.cornerEquiv (blockTwist χ).toRingEquiv with
    commutes' r := Subtype.ext <| by
      change (hb.cornerEquiv (blockTwist χ).toRingEquiv (algebraMap k hb.Corner r)).1 = _
      rw [IsIdempotentElem.val_cornerEquiv_apply, IsIdempotentElem.Corner.val_algebraMap,
        IsIdempotentElem.Corner.val_algebraMap]; exact map_smul (blockTwist χ) r b }

theorem blockTwistCornerAlgEquiv_def (χ : G →* kˣ) {b : k[G]} (hb : IsIdempotentElem b) (hχb :
    IsIdempotentElem (blockTwist χ b)) (x : hb.Corner) : blockTwistCornerAlgEquiv χ hb hχb x =
    hb.cornerEquiv (blockTwist χ).toRingEquiv x := (rfl)

@[simp, grind =] theorem val_blockTwistCornerAlgEquiv_apply (χ : G →* kˣ) {b : k[G]} (hb :
    IsIdempotentElem b) (hχb : IsIdempotentElem (blockTwist χ b)) (x : hb.Corner) :
    (blockTwistCornerAlgEquiv χ hb hχb x).1 = blockTwist χ x.1 := hb.val_cornerEquiv_apply
    (blockTwist χ).toRingEquiv x

@[simp, grind =] theorem val_blockTwistCornerAlgEquiv_symm_apply (χ : G →* kˣ) {b : k[G]} (hb :
    IsIdempotentElem b) (hχb : IsIdempotentElem (blockTwist χ b)) (y : hχb.Corner) :
    ((blockTwistCornerAlgEquiv χ hb hχb).symm y).1 = blockTwist χ⁻¹ y.1 :=
  (hb.val_cornerEquiv_symm_apply (blockTwist χ).toRingEquiv y).trans <| by
    change (blockTwist χ).symm y.1 = blockTwist χ⁻¹ y.1; rw [blockTwist_symm]

private theorem map_mem_span_singleton (σ : k[G] →+* k[G]) {b x : k[G]} (hx : x ∈ Ideal.span ({b} :
    Set k[G])) : σ x ∈ Ideal.span ({σ b} : Set k[G]) := by
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  exact Ideal.mem_span_singleton'.mpr ⟨σ a, (map_mul σ a b).symm⟩

/-- **Principal-ideal $k$-linear equivalence** between `Ideal.span {b}` and its `blockTwist χ`. -/
noncomputable def blockTwistSpanLinearEquiv (χ : G →* kˣ) (b : k[G]) : Ideal.span ({b} : Set k[G])
    ≃ₗ[k] Ideal.span ({blockTwist χ b} : Set k[G]) where
  toFun x := ⟨blockTwist χ x.1, map_mem_span_singleton (blockTwist χ).toRingHom x.2⟩
  invFun y := ⟨blockTwist χ⁻¹ y.1, by
    have h := map_mem_span_singleton (blockTwist χ⁻¹).toRingHom y.2
    rwa [show (blockTwist χ⁻¹).toRingHom (blockTwist χ b) = b by
      change blockTwist χ⁻¹ (blockTwist χ b) = b
      rw [← blockTwist_symm, AlgEquiv.symm_apply_apply]] at h⟩
  left_inv x := Subtype.ext <| by dsimp only; rw [← blockTwist_symm, AlgEquiv.symm_apply_apply]
  right_inv y := Subtype.ext <| by dsimp only; rw [← blockTwist_symm, AlgEquiv.apply_symm_apply]
  map_add' x y := Subtype.ext (map_add (blockTwist χ) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (blockTwist χ) r x.1)

@[simp, grind =] theorem coe_blockTwistSpanLinearEquiv_apply (χ : G →* kˣ) (b : k[G]) (x :
    Ideal.span ({b} : Set k[G])) : (blockTwistSpanLinearEquiv χ b x : k[G]) = blockTwist χ x.1 :=
    (rfl)

@[simp, grind =] theorem coe_blockTwistSpanLinearEquiv_symm_apply (χ : G →* kˣ) (b : k[G]) (y :
    Ideal.span ({blockTwist χ b} : Set k[G])) : ((blockTwistSpanLinearEquiv χ b).symm y : k[G]) =
    blockTwist χ⁻¹ y.1 := (rfl)

@[simp] theorem finrank_span_blockTwist (χ : G →* kˣ) (b : k[G]) : Module.finrank k (Ideal.span
    ({blockTwist χ b} : Set k[G])) = Module.finrank k (Ideal.span ({b} : Set k[G])) :=
    (blockTwistSpanLinearEquiv χ b).symm.finrank_eq
end BlockTwistSemiring
section BlockTwistCommRing
variable {k : Type u} {G : Type v} [CommRing k] [Monoid G]
@[simp] theorem charTwistOfModule'SemilinearEquiv_blockTwist_smul {H : Type v} [Group H] {M : Type
    w} [AddCommGroup M] [Module k M] [Module k[H] M] [IsScalarTower k k[H] M] (χ : H →* kˣ) (b :
    k[H]) (m : (Representation.charTwist χ (Representation.ofModule' (k := k) (G := H) M)).asModule)
    : Representation.charTwistOfModule'SemilinearEquiv χ M (blockTwist χ b • m) = b •
    Representation.charTwistOfModule'SemilinearEquiv χ M m := by
  rw [map_smulₛₗ]; change charTwist χ (blockTwist χ b) • _ = _; rw [charTwist_blockTwist]

@[simp] theorem blockTwist_mem_centralIdempotents_iff (χ : G →* kˣ) {e : k[G]} : blockTwist χ e ∈
    TauCeti.centralIdempotents k[G] ↔ e ∈ TauCeti.centralIdempotents k[G] :=
  ⟨fun h ↦ by
      have h' := (blockTwist χ).symm.toRingEquiv.map_mem_centralIdempotents h
      rwa [show (blockTwist χ).symm.toRingEquiv (blockTwist χ e) = e from
        (blockTwist χ).symm_apply_apply e] at h',
    fun h ↦ (blockTwist χ).toRingEquiv.map_mem_centralIdempotents h⟩

theorem isBlockIdempotent_blockTwist_iff (χ : G →* kˣ) {b : k[G]} : Ring.IsBlockIdempotent
    (blockTwist χ b) ↔ Ring.IsBlockIdempotent b := (blockTwist χ).toRingEquiv.isBlockIdempotent_iff

/-- `blockTwist χ` maps any block idempotent of `k[G]` to a block idempotent of `k[G]`. -/
theorem _root_.Ring.IsBlockIdempotent.blockTwist (χ : G →* kˣ) {b : k[G]} (hb :
    Ring.IsBlockIdempotent b) : Ring.IsBlockIdempotent (MonoidAlgebra.blockTwist χ b) := hb.map
    (MonoidAlgebra.blockTwist χ).toRingEquiv

/-- **Left `MulAction` of $G \to^* k^\times$ on `{b : k[G] // Ring.IsBlockIdempotent b}`**. -/
noncomputable instance instMulActionBlockIdempotent : MulAction (G →* kˣ) {b : k[G] //
    Ring.IsBlockIdempotent b} where
  smul χ B := ⟨blockTwist χ B.1, B.2.blockTwist χ⟩
  one_smul B := Subtype.ext <| by change blockTwist 1 B.1 = B.1; simp
  mul_smul χ₁ χ₂ B := Subtype.ext (blockTwist_mul χ₁ χ₂ B.1)

theorem smul_blockIdempotent_def (χ : G →* kˣ) (B : {b : k[G] // Ring.IsBlockIdempotent b}) : χ • B
    = ⟨blockTwist χ B.1, B.2.blockTwist χ⟩ := (rfl)

@[simp, grind =] theorem coe_smul_blockIdempotent (χ : G →* kˣ) (B : {b : k[G] //
    Ring.IsBlockIdempotent b}) : ((χ • B : {b : k[G] // Ring.IsBlockIdempotent b}) : k[G]) =
    blockTwist χ B.1 := (rfl)
end BlockTwistCommRing
section MapRingHomBlockTwist
variable {R S G : Type*} [CommSemiring R] [CommSemiring S] [Monoid G]
private theorem mapRingHom_blockTwist_of_eq (f : R →+* S) {ψ : G →* Rˣ} {θ : G →* Sˣ} (h : ∀ g, (θ g
    : S) = f (ψ g)) (x : R[G]) : mapRingHom G f (blockTwist ψ x) = blockTwist θ (mapRingHom G f x)
    := by
  have hinv (g : G) : f (((ψ g)⁻¹ : Rˣ) : R) = (((θ g)⁻¹ : Sˣ) : S) := by
    symm; rw [← mul_one (((θ g)⁻¹ : Sˣ) : S), ← map_one f, ← Units.mul_inv (ψ g), map_mul, ← h g,
      ← mul_assoc, Units.inv_mul, one_mul]
  ext g; rw [coeff_mapRingHom, coeff_blockTwist, coeff_blockTwist, coeff_mapRingHom, map_mul, hinv]

@[simp, grind =] theorem mapRingHom_blockTwist_comp (f : R →+* S) (ψ : G →* Rˣ) (x : R[G]) :
    mapRingHom G f (blockTwist ψ x) = blockTwist ((Units.map (f : R →* S)).comp ψ) (mapRingHom G f
    x) := mapRingHom_blockTwist_of_eq f (fun _ ↦ rfl) x
end MapRingHomBlockTwist
section HenselianCentralLiftTwist
variable {p : ℕ} {R : Type u} {F : Type v} {K : Type*} {G : Type w} [CommRing R] [HenselianLocalRing
  R] [Field F] [Algebra R F] [CommRing K] [Algebra R K] [Fact p.Prime] [CharP F p] [Group G] [Finite
  G] (hπ_surj : Function.Surjective (algebraMap R F)) (hπ_ker : RingHom.ker (algebraMap R F) =
  IsLocalRing.maximalIdeal R)
/-- Reducing `blockTwist (henselianCharLift χ) x` modulo $\mathfrak{m}_R$ twists by `χ`. -/
@[grind =] theorem mapRingHom_blockTwist_henselianCharLift (χ : G →* Fˣ) (x : R[G]) :
    mapRingHom G (algebraMap R F) (blockTwist (TauCeti.henselianCharLift (p := p) hπ_surj hπ_ker χ)
    x) = blockTwist χ (mapRingHom G (algebraMap R F) x) := mapRingHom_blockTwist_of_eq (algebraMap R
    F) (fun g ↦ (TauCeti.algebraMap_henselianCharLift (p := p) hπ_surj hπ_ker χ g).symm) x

/-- **Compatibility of Henselian `centralLift` with character twisting** in $R[G]$. -/
theorem centralLift_blockTwist (χ : G →* Fˣ) {b : F[G]} (hb : b ∈ TauCeti.centralIdempotents F[G])
    (hχb : blockTwist χ b ∈ TauCeti.centralIdempotents F[G]) : centralLift hπ_surj hπ_ker hχb =
    blockTwist (TauCeti.henselianCharLift (p := p) hπ_surj hπ_ker χ) (centralLift hπ_surj hπ_ker hb)
    := (centralLift_eq_iff hπ_surj hπ_ker hχb ((blockTwist_mem_centralIdempotents_iff _).mpr
    (centralLift_mem_centralIdempotents hπ_surj hπ_ker hb))).mpr <| by
      rw [mapRingHom_blockTwist_henselianCharLift, mapRingHom_centralLift]

/-- **Generic-fiber compatibility of `centralLift` with character twisting** in $K[G]$. -/
theorem mapRingHom_centralLift_blockTwist (χ : G →* Fˣ) {b : F[G]} (hb : b ∈
    TauCeti.centralIdempotents F[G]) (hχb : blockTwist χ b ∈ TauCeti.centralIdempotents F[G]) :
    mapRingHom G (algebraMap R K) (centralLift hπ_surj hπ_ker hχb) = blockTwist ((Units.map
    (algebraMap R K : R →* K)).comp (TauCeti.henselianCharLift (p := p) hπ_surj hπ_ker χ))
    (mapRingHom G (algebraMap R K) (centralLift hπ_surj hπ_ker hb)) := by
  rw [centralLift_blockTwist hπ_surj hπ_ker χ hb hχb, mapRingHom_blockTwist_comp]
end HenselianCentralLiftTwist
end MonoidAlgebra
namespace TauCeti.Representation
/-- Twisting `splitCentralIdempotent ρ` by `χ` gives `splitCentralIdempotent (ρ.charTwist χ)`. -/
@[simp, grind =] theorem blockTwist_splitCentralIdempotent {K : Type u} {G : Type v} {V : Type w}
    [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module K V] (χ : G →* Kˣ) (ρ :
    _root_.Representation K G V) : blockTwist χ (splitCentralIdempotent ρ) = splitCentralIdempotent
    (_root_.Representation.charTwist χ ρ) := by
  ext g; rw [coeff_blockTwist, splitCentralIdempotent_coeff, splitCentralIdempotent_coeff,
    _root_.Representation.char_charTwist, _root_.Representation.char_charTwist, map_one,
    Units.val_one, one_mul, map_inv]; ring
end TauCeti.Representation
/-! ### 2. Module & Character Block Bijections and Cartan/Decomposition Preservation -/
namespace MonoidAlgebra
/-- `BelongsToBlock b` is invariant under $k[G]$-linear equivalence. -/
theorem belongsToBlock_congr {k G M N : Type*} [Semiring k] [Monoid G] [AddCommMonoid M] [Module
    k[G] M] [AddCommMonoid N] [Module k[G] N] {b : k[G]} (e : M ≃ₗ[k[G]] N) : BelongsToBlock b M ↔
    BelongsToBlock b N := by
  simp only [belongsToBlock_iff]; exact ⟨fun h n ↦ e.symm.injective (by rw [map_smul, h _]),
    fun h m ↦ e.injective (by rw [map_smul, h _])⟩

theorem belongsToBlock_blockTwist_charTwist_asModule_iff {k G V : Type*} [CommSemiring k] [Monoid G]
    [AddCommMonoid V] [Module k V] (χ : G →* kˣ) (b : k[G]) (ρ : Representation k G V) :
    BelongsToBlock (blockTwist χ b) (Representation.charTwist χ ρ).asModule ↔ BelongsToBlock b
    ρ.asModule := by
  rw [belongsToBlock_asModule_iff, belongsToBlock_asModule_iff, asAlgebraHom_charTwist_blockTwist]

/-- `(charTwist χ (ofModule' M)).asModule` belongs to `blockTwist χ b` iff $M$ belongs to `b`. -/
theorem belongsToBlock_blockTwist_charTwist_ofModule'_iff {k : Type u} {G : Type v} [CommRing k]
    [Group G] (χ : G →* kˣ) (b : k[G]) (M : Type w) [AddCommGroup M] [Module k M] [Module k[G] M]
    [IsScalarTower k k[G] M] : BelongsToBlock (blockTwist χ b) (Representation.charTwist χ
    (Representation.ofModule' (k := k) (G := G) M)).asModule ↔ BelongsToBlock b M := by
  rw [belongsToBlock_blockTwist_charTwist_asModule_iff, belongsToBlock_congr
    (TauCeti.Representation.ofModule'AsModuleEquiv M)]

theorem belongsToBlock_blockTwist_fdRep_charTwist_iff {k G : Type u} [Field k] [Group G] (χ : G →*
    kˣ) (b : k[G]) (W : FDRep k G) : BelongsToBlock (blockTwist χ b) (Representation.asModule
    (FDRep.of (Representation.charTwist χ W.ρ)).ρ) ↔ BelongsToBlock b (Representation.asModule W.ρ)
    := by rw [FDRep.of_ρ', belongsToBlock_blockTwist_charTwist_asModule_iff]
end MonoidAlgebra
private noncomputable def linearEquivBaseOfCharTwistSemilinear {k : Type u} {G : Type v} [CommRing
    k] [Group G] {M₁ M₂ : Type*} [AddCommGroup M₁] [Module k M₁] [Module k[G] M₁] [IsScalarTower k
    k[G] M₁] [AddCommGroup M₂] [Module k M₂] [Module k[G] M₂] [IsScalarTower k k[G] M₂] (χ : G →*
    kˣ) (e : M₁ ≃ₛₗ[((MonoidAlgebra.charTwist χ).toRingEquiv : k[G] →+* k[G])] M₂) : M₁ ≃ₗ[k] M₂ :=
  { e.toAddEquiv with
    map_smul' r x := by
      change e (r • x) = r • e x
      rw [← algebraMap_smul k[G] r x, map_smulₛₗ, ← algebraMap_smul k[G] r]
      change MonoidAlgebra.charTwist χ (algebraMap k k[G] r) • _ = _
      rw [(MonoidAlgebra.charTwist χ).commutes r] }
namespace TauCeti
section GeneralSimpleTwistPerm
variable {k G : Type u} [CommRing k] [Group G]
private noncomputable def charTwistOfModule'LinearEquivCharTwistFG (χ : G →* kˣ) (M :
    FGModuleCat.{u} k[G]) : (_root_.Representation.charTwist χ (_root_.Representation.ofModule'
    M.obj)).asModule ≃ₗ[k[G]] (charTwistFG χ M : Type u) :=
    (_root_.Representation.tprodOfModule'LinearEquivCharTwist χ M.obj).symm.trans
    (tprodLinearEquivCharTwistFG χ M)

private noncomputable def charTwistFGSemilinearEquiv (χ : G →* kˣ) (M : FGModuleCat.{u} k[G]) :
    (charTwistFG χ M : Type u) ≃ₛₗ[((MonoidAlgebra.charTwist χ).toRingEquiv : k[G] →+* k[G])] M.obj
    := (charTwistOfModule'LinearEquivCharTwistFG χ M).symm.trans
    (_root_.Representation.charTwistOfModule'SemilinearEquiv χ M.obj)

private noncomputable def untwistCharTwistFGLinearEquiv (χ : G →* kˣ) {M N L : FGModuleCat.{u} k[G]}
    (eN : (charTwistFG χ M : Type u) ≃ₗ[k[G]] N) (eL : (charTwistFG χ⁻¹ N : Type u) ≃ₗ[k[G]] L) : (M
    : Type u) ≃ₗ[k[G]] L :=
  let s₁ := charTwistFGSemilinearEquiv χ M; let s₂ := charTwistFGSemilinearEquiv χ⁻¹ N
  { s₁.symm.toAddEquiv.trans (eN.toAddEquiv.trans (s₂.symm.toAddEquiv.trans eL.toAddEquiv)) with
    map_smul' r x := by
      change eL (s₂.symm (eN (s₁.symm (r • x)))) = r • eL (s₂.symm (eN (s₁.symm x)))
      rw [map_smulₛₗ s₁.symm, eN.map_smul, map_smulₛₗ s₂.symm, eL.map_smul]
      refine congrArg (· • _) <| by
        change (MonoidAlgebra.charTwist χ⁻¹).symm ((MonoidAlgebra.charTwist χ).symm r) = r
        rw [MonoidAlgebra.charTwist_symm χ, AlgEquiv.symm_apply_apply] }

@[simp] theorem finrank_charTwistFG (χ : G →* kˣ) (M : FGModuleCat.{u} k[G]) : Module.finrank k
    (charTwistFG χ M).obj = Module.finrank k M.obj := (linearEquivBaseOfCharTwistSemilinear χ
    (charTwistFGSemilinearEquiv χ M)).finrank_eq

theorem belongsToBlock_blockTwist_charTwistFG_iff (χ : G →* kˣ) (b : k[G]) (M :
    FGModuleCat.{u} k[G]) : BelongsToBlock (blockTwist χ b) (charTwistFG χ M) ↔ BelongsToBlock b M
    := by
  rw [← belongsToBlock_congr (charTwistOfModule'LinearEquivCharTwistFG χ M),
    belongsToBlock_blockTwist_charTwist_ofModule'_iff]

private noncomputable def charTwistOfModule'LinearEquivCharTwistProj (χ : G →* kˣ) (P :
    (finiteProjectiveModules k[G]).FullSubcategory) : (_root_.Representation.charTwist χ
    (_root_.Representation.ofModule' P.obj)).asModule ≃ₗ[k[G]] ((charTwistProj χ P).obj : Type u) :=
    by
  have : Module.Finite k[G] P.obj := (finiteProjectiveModules_iff.mp P.property).1
  have : Module.Finite k[G] (charTwistProj χ P).obj := (finiteProjectiveModules_iff.mp
    (charTwistProj χ P).property).1
  exact (charTwistOfModule'LinearEquivCharTwistFG χ (FGModuleCat.of k[G] P.obj)).trans
    (((ModuleCat.isFG k[G]).ι.mapIso (CategoryTheory.eqToIso (fgModuleCat_of_charTwistProj χ
    P)).symm).toLinearEquiv)

theorem belongsToBlock_blockTwist_charTwistProj_iff (χ : G →* kˣ) (b : k[G]) (P :
    (finiteProjectiveModules k[G]).FullSubcategory) : BelongsToBlock (blockTwist χ b) (charTwistProj
    χ P).obj ↔ BelongsToBlock b P.obj := by
  rw [← belongsToBlock_congr (charTwistOfModule'LinearEquivCharTwistProj χ P),
    belongsToBlock_blockTwist_charTwist_ofModule'_iff]
section ExhaustiveFamily
variable {I : Type*} (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)] (hSnoniso :
  Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j)) (hSexhaustive : IsExhaustiveSimpleFamily
  S)
private theorem exists_charTwistFG_linearEquiv (hSexhaustive : IsExhaustiveSimpleFamily S)
    (χ : G →* kˣ) (i : I) : ∃ j, Nonempty ((charTwistFG χ (S i) : Type u) ≃ₗ[k[G]] S j) :=
  (isExhaustiveSimpleFamily_iff S).mp hSexhaustive (charTwistFG χ (S i)) inferInstance

/-- **Character-twist permutation** of an exhaustive pairwise-nonisomorphic simple family `S`. -/
noncomputable def charTwistSimpleIndexEquiv (χ : G →* kˣ) : Equiv.Perm I where
  toFun i := (exists_charTwistFG_linearEquiv S hSexhaustive χ i).choose
  invFun i := (exists_charTwistFG_linearEquiv S hSexhaustive χ⁻¹ i).choose
  left_inv i := by
    obtain ⟨ej⟩ := (exists_charTwistFG_linearEquiv S hSexhaustive χ i).choose_spec
    obtain ⟨ei'⟩ := (exists_charTwistFG_linearEquiv S hSexhaustive χ⁻¹ _).choose_spec
    exact by_contra fun h ↦ (hSnoniso (Ne.symm h)).false (untwistCharTwistFGLinearEquiv χ ej ei')
  right_inv j := by
    obtain ⟨ei⟩ := (exists_charTwistFG_linearEquiv S hSexhaustive χ⁻¹ j).choose_spec
    obtain ⟨ej'⟩ := (exists_charTwistFG_linearEquiv S hSexhaustive χ _).choose_spec
    exact by_contra fun h ↦
      (hSnoniso (Ne.symm h)).false (untwistCharTwistFGLinearEquiv χ⁻¹ ei (inv_inv χ ▸ ej'))

private noncomputable def charTwistSimpleIndexLinearEquiv (χ : G →* kˣ) (i : I) : (charTwistFG χ (S
    i) : Type u) ≃ₗ[k[G]] S (charTwistSimpleIndexEquiv S hSnoniso hSexhaustive χ i) :=
    (exists_charTwistFG_linearEquiv S hSexhaustive χ i).choose_spec.some

@[simp] theorem charTwistSimpleIndexEquiv_eq_iff (χ : G →* kˣ) {i j : I} : charTwistSimpleIndexEquiv
    S hSnoniso hSexhaustive χ i = j ↔ Nonempty ((charTwistFG χ (S i) : Type u) ≃ₗ[k[G]] S j) :=
  ⟨fun h ↦ h ▸ ⟨charTwistSimpleIndexLinearEquiv S hSnoniso hSexhaustive χ i⟩,
    fun ⟨e⟩ ↦ by_contra fun hne ↦ (hSnoniso hne).false
      ((charTwistSimpleIndexLinearEquiv S hSnoniso hSexhaustive χ i).symm.trans e)⟩

theorem belongsToBlock_blockTwist_charTwistSimpleIndexEquiv_iff (χ : G →* kˣ) (b : k[G]) (i
    : I) : BelongsToBlock (blockTwist χ b) (S (charTwistSimpleIndexEquiv S hSnoniso hSexhaustive χ
    i)) ↔ BelongsToBlock b (S i) := by
  rw [← belongsToBlock_congr (charTwistSimpleIndexLinearEquiv S hSnoniso hSexhaustive χ i),
    belongsToBlock_blockTwist_charTwistFG_iff]

@[simp] theorem finrank_charTwistSimpleIndexEquiv (χ : G →* kˣ) (i : I) : Module.finrank k (S
    (charTwistSimpleIndexEquiv S hSnoniso hSexhaustive χ i)).obj = Module.finrank k (S i).obj := by
  rw [← ((charTwistSimpleIndexLinearEquiv S hSnoniso hSexhaustive χ i).restrictScalars
    k).finrank_eq, finrank_charTwistFG]

private theorem nonempty_charTwistProj_linearEquiv_charTwistSimpleIndexEquiv {P : I →
    (finiteProjectiveModules k[G]).FullSubcategory} {f : ∀ m, (P m).obj →ₗ[k[G]] S m} (hf : ∀ m,
    IsProjectiveCover (f m)) (χ : G →* kˣ) (i : I) : Nonempty (((charTwistProj χ (P i)).obj : Type
    u) ≃ₗ[k[G]] (P (charTwistSimpleIndexEquiv S hSnoniso hSexhaustive χ i)).obj) := by
  let eS := (charTwistOfModule'LinearEquivCharTwistFG χ (S i)).trans
    (charTwistSimpleIndexLinearEquiv S hSnoniso hSexhaustive χ i)
  have heS_ker : IsSuperfluous (LinearMap.ker eS.toLinearMap) := LinearEquiv.ker eS ▸
    isSuperfluous_bot
  obtain ⟨eP, -⟩ := (((_root_.Representation.isProjectiveCover_charTwistMap_iff χ (f i)).mpr (hf
    i)).comp eS.surjective heS_ker).exists_linearEquiv (hf (charTwistSimpleIndexEquiv S hSnoniso
    hSexhaustive χ i))
  exact ⟨(charTwistOfModule'LinearEquivCharTwistProj χ (P i)).symm.trans eP⟩
end ExhaustiveFamily
end GeneralSimpleTwistPerm
private theorem jordanHolderCoordinate_ofLinearCharacter_mul {F G : Type u} {I : Type*} [Field F]
    [Group G] [Finite G] [IsArtinianRing F[G]] [Finite I] (S : I → FGModuleCat.{u} F[G]) [∀ i,
    IsSimpleModule F[G] (S i)] (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S) (χ : G →* Fˣ) (i : I) (x : ExactK0
    (finiteModulesExactStructure F[G])) : jordanHolderCoordinate F[G] (S (charTwistSimpleIndexEquiv
    S hSnoniso hSexhaustive χ i)) (ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter
    χ)) * x) = jordanHolderCoordinate F[G] (S i) x := by
  classical
  let _ := Fintype.ofFinite I; set e := charTwistSimpleIndexEquiv S hSnoniso hSexhaustive χ
  let bS := simpleClassBasis S hSnoniso hSexhaustive; conv_lhs => rw [← bS.sum_repr x]
  rw [Finset.mul_sum, map_sum]; have hterm : ∀ m : I, jordanHolderCoordinate F[G] (S (e i))
      (ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter χ)) * (bS.repr x m • bS m)) =
      if m = i then bS.repr x m else 0 := fun m ↦ by
    rw [simpleClassBasis_apply S hSnoniso hSexhaustive m, mul_smul_comm, ← exactK0_of_charTwistFG χ
      (S m), ExactK0.of_congr.{u} (ObjectProperty.isoMk _ (charTwistSimpleIndexLinearEquiv S
      hSnoniso hSexhaustive χ m).toModuleIso), map_zsmul, smul_eq_mul]
    have hcoord := jordanHolderCoordinate_exactK0OfFamily S hSnoniso (e i) (e m)
    rw [exactK0OfFamily_apply] at hcoord; rw [hcoord, e.injective.eq_iff]; split_ifs <;> ring
  simp_rw [hterm]; rw [Finset.sum_ite_eq' Finset.univ i, ite_eq_left (Finset.mem_univ i),
    simpleClassBasis_repr_apply]
end TauCeti
/-! ### 3. Principal-Block Twist Theorem and Degree-One Transfer Equivalences -/
namespace MonoidAlgebra
/-- Any nontrivial $k[G]$-module can belong to at most one block idempotent. -/
theorem eq_of_isBlockIdempotent_of_belongsToBlock {k G M : Type*} [Ring k] [Monoid G] [AddCommMonoid
    M] [Module k[G] M] [Nontrivial M] {b b' : k[G]} (hb : Ring.IsBlockIdempotent b) (hb' :
    Ring.IsBlockIdempotent b') (hM : BelongsToBlock b M) (hM' : BelongsToBlock b' M) : b = b' := by
  by_contra hne; have := subsingleton_linearMap_of_isBlockIdempotent_ne hb hb' hne hM hM'
  exact one_ne_zero (α := Module.End k[G] M) (Subsingleton.elim _ _)
section PrincipalBlockTwist
variable {F G : Type u} [Field F] [Group G] [Finite G]
/-- `(Representation.ofLinearCharacter χ).asModule` belongs to `blockTwist χ b₀`. -/
theorem belongsToBlock_blockTwist_principalBlockIdempotent_ofLinearCharacter (χ : G →* Fˣ) :
    BelongsToBlock (blockTwist χ (principalBlockIdempotent F G)) (Representation.ofLinearCharacter
    χ).asModule := by
  rw [← Representation.charTwist_trivial χ, belongsToBlock_blockTwist_charTwist_asModule_iff]
  exact belongsToBlock_principalBlockIdempotent_trivial F G

/-- **Principal-Block Twist Theorem**: if $V_\chi$ belongs to $b$, then $b = \tau_\chi(b_0)$. -/
theorem eq_blockTwist_principalBlockIdempotent_of_belongsToBlock_ofLinearCharacter {b : F[G]} (hb :
    Ring.IsBlockIdempotent b) {χ : G →* Fˣ} (hχ : BelongsToBlock b (Representation.ofLinearCharacter
    χ).asModule) : b = blockTwist χ (principalBlockIdempotent F G) :=
  have := (Representation.ofLinearCharacter χ).asModuleEquiv.toEquiv.nontrivial
  eq_of_isBlockIdempotent_of_belongsToBlock hb ((isBlockIdempotent_principalBlockIdempotent F
    G).blockTwist χ) hχ (belongsToBlock_blockTwist_principalBlockIdempotent_ofLinearCharacter χ)

/-- If $\dim_F M = 1$ in block $b$, then $b = \tau_\chi(b_0)$ and $b_0 F[G] b_0 \simeq b F[G] b$. -/
theorem exists_eq_blockTwist_principalBlockIdempotent_of_finrank_eq_one {M : Type w} [AddCommGroup
    M] [Module F M] [Module F[G] M] [IsScalarTower F F[G] M] {b : F[G]} (hb : Ring.IsBlockIdempotent
    b) (hM : BelongsToBlock b M) (hfin : Module.finrank F M = 1) : ∃ χ : G →* Fˣ, b = blockTwist χ
    (principalBlockIdempotent F G) ∧ Nonempty ((isBlockIdempotent_principalBlockIdempotent F
    G).isIdempotentElem.Corner ≃ₐ[F] hb.isIdempotentElem.Corner) := by
  have : FiniteDimensional F M := Module.finite_of_finrank_pos (by omega)
  obtain ⟨χ, ⟨e⟩⟩ := (Representation.finrank_eq_one_iff_exists_equiv_ofLinearCharacter
    (Representation.ofModule' (k := F) (G := G) M)).mp hfin
  have hb_eq := eq_blockTwist_principalBlockIdempotent_of_belongsToBlock_ofLinearCharacter hb
    ((belongsToBlock_congr ((TauCeti.Representation.ofModule'AsModuleEquiv M).symm.trans
    (TauCeti.Representation.asModuleLinearEquivOfEquiv e))).mp hM)
  subst hb_eq; exact ⟨χ, rfl, ⟨blockTwistCornerAlgEquiv χ
    (isBlockIdempotent_principalBlockIdempotent F G).isIdempotentElem hb.isIdempotentElem⟩⟩

/-- **Modular degree-$1$ block transfer equivalence** between an arbitrary block and $b_0$. -/
theorem exists_isBlockIdempotent_forall_finrank_eq_one_iff : (∃ b : F[G], Ring.IsBlockIdempotent b ∧
    ∀ (M : Type u) [AddCommGroup M] [Module F M] [Module F[G] M] [IsScalarTower F F[G] M],
    IsSimpleModule F[G] M → BelongsToBlock b M → Module.finrank F M = 1) ↔ ∀ (M : Type u)
    [AddCommGroup M] [Module F M] [Module F[G] M] [IsScalarTower F F[G] M], IsSimpleModule F[G] M →
    BelongsToBlock (principalBlockIdempotent F G) M → Module.finrank F M = 1 := by
  refine ⟨fun ⟨b, hb, hall⟩ M _ _ _ _ hsimp hM₀ ↦ ?_,
    fun h ↦ ⟨principalBlockIdempotent F G, isBlockIdempotent_principalBlockIdempotent F G, h⟩⟩
  obtain ⟨𝔪, hsimp₀, hb₀⟩ := exists_isSimpleModule_belongsToBlock hb
  obtain ⟨χ, rfl, -⟩ := exists_eq_blockTwist_principalBlockIdempotent_of_finrank_eq_one hb hb₀ (hall
    (F[G] ⧸ 𝔪) hsimp₀ hb₀)
  rw [← (linearEquivBaseOfCharTwistSemilinear χ (Representation.charTwistOfModule'SemilinearEquiv χ
    M)).finrank_eq]
  exact hall _ ((Representation.isSimpleModule_charTwist_ofModule'_iff χ M).mpr hsimp)
    ((belongsToBlock_blockTwist_charTwist_ofModule'_iff χ (principalBlockIdempotent F G) M).mpr hM₀)
end PrincipalBlockTwist
private theorem exists_isSimpleModule_belongsToBlock_of_central {A : Type*} [Ring A] {e : A} (he : e
    ∈ TauCeti.centralIdempotents A) (he0 : e ≠ 0) : ∃ 𝔪 : Ideal A, IsSimpleModule A (A ⧸ 𝔪) ∧ ∀ q :
    A ⧸ 𝔪, e • q = q := by
  have he_idem := TauCeti.isIdempotentElem_of_mem_centralIdempotents he
  have hproper : (Ideal.span {1 - e} : Ideal A) ≠ ⊤ := fun htop ↦ by
    have hmul : (1 : A) * (1 - e) = 1 := (TauCeti.mem_span_singleton_iff_mul_eq_self
      he_idem.one_sub).mp (htop ▸ Submodule.mem_top)
    rw [one_mul, sub_eq_self] at hmul; exact he0 hmul
  obtain ⟨𝔪, hmax, hle⟩ := Ideal.exists_le_maximal (Ideal.span {1 - e}) hproper
  refine ⟨𝔪, isSimpleModule_iff_isCoatom.mpr hmax.out,
    fun q ↦ Submodule.Quotient.induction_on 𝔪 q fun x ↦ ?_⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, Submodule.Quotient.eq, show e * x - x = -(x •
    (1 - e)) by rw [smul_eq_mul, mul_sub, mul_one, TauCeti.mul_comm_of_mem_centralIdempotents he x,
      neg_sub]]
  exact 𝔪.neg_mem (𝔪.smul_mem x (hle (Ideal.mem_span_singleton_self (1 - e))))
section OrdinaryPrincipalTwist
variable {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [IsAdicComplete
  (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K] [Field F] [Algebra R
  F] [Group G] [Finite G] (hπ_surj : Function.Surjective (algebraMap R F)) (hπ_ker : RingHom.ker
  (algebraMap R F) = IsLocalRing.maximalIdeal R)
/-- If $\dim_K W = 1$ in lifted block $\hat{b}_K$, then $b = \tau_\chi(b_0)$ for some $\chi$. -/
theorem exists_eq_blockTwist_principalBlockIdempotent_of_ordinary_finrank_eq_one {W : Type u}
    [AddCommGroup W] [Module K W] [Module K[G] W] [IsScalarTower K K[G] W] {b : F[G]} (hb :
    Ring.IsBlockIdempotent b) (hW : BelongsToBlock (mapRingHom G (algebraMap R K) (centralLift
    hπ_surj hπ_ker hb.mem_centralIdempotents)) W) (hfin : Module.finrank K W = 1) : ∃ χ : G →* Fˣ, b
    = blockTwist χ (principalBlockIdempotent F G) := by
  let _ := Fintype.ofFinite G; let ρ := Representation.ofModule' (k := K) (G := G) W
  have : FiniteDimensional K W := Module.finite_of_finrank_pos (by omega)
  let _ : Module R W := Module.compHom W (algebraMap R K)
  have : IsScalarTower R K W := IsScalarTower.of_compHom R K W
  have : Module.IsTorsionFree R W := .trans_faithfulSMul R K W
  obtain ⟨L, -, hfinL, hfreeL, ⟨eL⟩⟩ := TauCeti.exists_stableLattice_of_finiteDimensional (R := R) ρ
  let _ : Module.Finite R L.toSubmodule := hfinL; let _ : Module.Free R L.toSubmodule := hfreeL
  set bLift := centralLift hπ_surj hπ_ker hb.mem_centralIdempotents
  set eK := mapRingHom G (algebraMap R K) bLift
  have hρ_b : ρ.asAlgebraHom eK = 1 := (belongsToBlock_asModule_iff ρ eK).mp ((belongsToBlock_congr
    (TauCeti.Representation.ofModule'AsModuleEquiv W).symm).mp hW)
  have hL_map (a : R[G]) (x : L.toSubmodule) : ((L.toRepresentation.asAlgebraHom a x :
      L.toSubmodule) : W) = ρ.asAlgebraHom (mapRingHom G (algebraMap R K) a) x.1 := by
    induction a using MonoidAlgebra.induction_linear <;> simp_all [mapRingHom_single,
      Representation.asAlgebraHom_single, algebraMap_smul, Subrepresentation.toRepresentation_apply]
  have hL_b : L.toRepresentation.asAlgebraHom bLift = 1 := LinearMap.ext fun x ↦ Subtype.ext <| by
    rw [hL_map, hρ_b, Module.End.one_eq_id, LinearMap.id_apply, Module.End.one_eq_id,
      LinearMap.id_apply]
  have hF_map (a : R[G]) : (Representation.baseChange F L.toRepresentation).asAlgebraHom
      (mapRingHom G (algebraMap R F) a) = (L.toRepresentation.asAlgebraHom a).baseChange F := by
    induction a using MonoidAlgebra.induction_linear <;>
      { ext z; simp_all [mapRingHom_single, Representation.asAlgebraHom_single] }
  have hF_b : BelongsToBlock b (Representation.baseChange F L.toRepresentation).asModule := by
    rw [belongsToBlock_asModule_iff, ← mapRingHom_centralLift hπ_surj hπ_ker
      hb.mem_centralIdempotents, hF_map, hL_b, Module.End.one_eq_id, LinearMap.baseChange_id,
      Module.End.one_eq_id]
  have hF_fin : @Module.finrank F (Representation.baseChange F L.toRepresentation).asModule _
      AddCommGroup.toAddCommMonoid _ = 1 := by
    have hK_fin := eL.toLinearEquiv.finrank_eq.trans hfin
    rw [(Representation.baseChange F L.toRepresentation).asModuleEquiv.finrank_eq,
      Module.finrank_baseChange]; rwa [Module.finrank_baseChange] at hK_fin
  exact (exists_eq_blockTwist_principalBlockIdempotent_of_finrank_eq_one (M :=
    (Representation.baseChange F L.toRepresentation).asModule) hb hF_b hF_fin).imp fun _ h ↦ h.1

/-- **Ordinary rank-$1$ block transfer equivalence** between an arbitrary block and $b_0$. -/
theorem exists_isBlockIdempotent_forall_ordinary_finrank_eq_one_iff (p : ℕ) [Fact p.Prime] [CharP F
    p] : (∃ (b : F[G]) (hb : Ring.IsBlockIdempotent b), ∀ (W : Type u) [AddCommGroup W] [Module K W]
    [Module K[G] W] [IsScalarTower K K[G] W], IsSimpleModule K[G] W → BelongsToBlock (mapRingHom G
    (algebraMap R K) (centralLift hπ_surj hπ_ker hb.mem_centralIdempotents)) W → Module.finrank K W
    = 1) ↔ ∀ (W : Type u) [AddCommGroup W] [Module K W] [Module K[G] W] [IsScalarTower K K[G] W],
    IsSimpleModule K[G] W → BelongsToBlock (mapRingHom G (algebraMap R K) (centralLift hπ_surj
    hπ_ker (isBlockIdempotent_principalBlockIdempotent F G).mem_centralIdempotents)) W →
    Module.finrank K W = 1 := by
  refine ⟨fun ⟨b, hb, hall⟩ W _ _ _ _ hsimp hW₀ ↦ ?_,
    fun h ↦ ⟨principalBlockIdempotent F G, isBlockIdempotent_principalBlockIdempotent F G, h⟩⟩
  set bLift := centralLift hπ_surj hπ_ker hb.mem_centralIdempotents
  set eK := mapRingHom G (algebraMap R K) bLift
  have hbLift := (Ring.isBlockIdempotent_centralLift_iff hπ_surj hπ_ker
    hb.mem_centralIdempotents).mpr hb
  have heK_cent : eK ∈ TauCeti.centralIdempotents K[G] := TauCeti.mem_centralIdempotents.mpr
    ⟨hbLift.isIdempotentElem.map (mapRingHom G (algebraMap R K)), Subring.mem_center_iff.mpr <|
    Subalgebra.mem_center_iff.mp <| mapRingHom_mem_center G (algebraMap R K) <|
    Subalgebra.mem_center_iff.mpr <| Subring.mem_center_iff.mp (TauCeti.mem_centralIdempotents.mp
    hbLift.mem_centralIdempotents).2⟩
  have heK_ne : eK ≠ 0 := fun h0 ↦ hbLift.ne_zero <| by
    ext g; exact FaithfulSMul.algebraMap_injective R K <| by
      simpa only [eK, coeff_mapRingHom, coeff_zero, Finsupp.zero_apply, map_zero] using
        congrArg (fun z : K[G] ↦ z.coeff g) h0
  obtain ⟨𝔪, hsimp₀, hm₀⟩ := exists_isSimpleModule_belongsToBlock_of_central heK_cent heK_ne
  have hb₀ : BelongsToBlock eK (K[G] ⧸ 𝔪) := belongsToBlock_iff.mpr hm₀
  obtain ⟨χ, rfl⟩ := exists_eq_blockTwist_principalBlockIdempotent_of_ordinary_finrank_eq_one
    hπ_surj hπ_ker hb hb₀ (hall (K[G] ⧸ 𝔪) hsimp₀ hb₀)
  let χK : G →* Kˣ := (Units.map (algebraMap R K : R →* K)).comp (TauCeti.henselianCharLift (p := p)
    hπ_surj hπ_ker χ)
  have hb0_mem := (isBlockIdempotent_principalBlockIdempotent F G).mem_centralIdempotents
  have heK_eq : eK = blockTwist χK (mapRingHom G (algebraMap R K) (centralLift hπ_surj hπ_ker
    hb0_mem)) := mapRingHom_centralLift_blockTwist (p := p) hπ_surj hπ_ker χ hb0_mem
    hb.mem_centralIdempotents
  rw [← (linearEquivBaseOfCharTwistSemilinear χK (Representation.charTwistOfModule'SemilinearEquiv
    χK W)).finrank_eq]
  exact hall _ ((Representation.isSimpleModule_charTwist_ofModule'_iff χK W).mpr hsimp)
    (by rw [heK_eq, belongsToBlock_blockTwist_charTwist_ofModule'_iff]; exact hW₀)
end OrdinaryPrincipalTwist
end MonoidAlgebra
namespace TauCeti
section PModularShared
variable {p : ℕ} {R K F G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Field K] [Algebra R K] [IsFractionRing R K]
  [Field F] [Algebra R F] [Fact p.Prime] [CharP F p] [Group G] {hπ_surj : Function.Surjective
  (algebraMap R F)} {hπ_ker : RingHom.ker (algebraMap R F) = IsLocalRing.maximalIdeal R}
section FiniteGroupPModular
variable [Finite G]
namespace LinearBrauerChar
/-- **Left action of $\mathrm{LBr}(G)$ on modular $p$-blocks** via `linearBrauerCharEquiv`. -/
noncomputable instance instSMulBlockIdempotent : SMul (LinearBrauerChar p K G hπ_surj hπ_ker) {b :
    F[G] // Ring.IsBlockIdempotent b} := ⟨fun lam B ↦ linearBrauerCharEquiv hπ_surj hπ_ker lam • B⟩

/-- **Left `MulAction` of $\mathrm{LBr}(G)$ on modular $p$-blocks**. -/
noncomputable instance instMulActionBlockIdempotent : MulAction (LinearBrauerChar p K G hπ_surj
    hπ_ker) {b : F[G] // Ring.IsBlockIdempotent b} where
  one_smul B := Subtype.ext <| by
    change blockTwist (linearBrauerCharEquiv hπ_surj hπ_ker 1) B.1 = B.1; simp
  mul_smul lam₁ lam₂ B := Subtype.ext <| by
    change blockTwist (linearBrauerCharEquiv hπ_surj hπ_ker (lam₁ * lam₂)) B.1 = _
    rw [map_mul, blockTwist_mul]; rfl

theorem smul_blockIdempotent_def (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (B : {b : F[G] //
    Ring.IsBlockIdempotent b}) : lam • B = linearBrauerCharEquiv hπ_surj hπ_ker lam • B := (rfl)

@[simp, grind =] theorem coe_smul_blockIdempotent (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (B :
    {b : F[G] // Ring.IsBlockIdempotent b}) : ((lam • B : {b : F[G] // Ring.IsBlockIdempotent b}) :
    F[G]) = blockTwist (linearBrauerCharEquiv hπ_surj hπ_ker lam) B.1 :=
    MonoidAlgebra.coe_smul_blockIdempotent _ B

@[simp, grind =] theorem ofLinearCharacter_smul_blockIdempotent (χ : G →* Fˣ) (B : {b : F[G] //
    Ring.IsBlockIdempotent b}) : ofLinearCharacter (p := p) (K := K) hπ_surj hπ_ker χ • B = χ • B :=
  by rw [smul_blockIdempotent_def, linearBrauerCharEquiv_ofLinearCharacter]

/-- On modular blocks, $\widehat{\lambda \cdot B} = \tau_{\hat{\lambda}}(\hat{b})$. -/
theorem centralLift_smul_blockIdempotent (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (B : {b :
    F[G] // Ring.IsBlockIdempotent b}) : centralLift hπ_surj hπ_ker (lam •
    B).2.mem_centralIdempotents = blockTwist lam.lift (centralLift hπ_surj hπ_ker
    B.2.mem_centralIdempotents) := by
  rw [lam.lift_def, ← centralLift_blockTwist hπ_surj hπ_ker _ B.2.mem_centralIdempotents
    ((blockTwist_mem_centralIdempotents_iff _).mpr B.2.mem_centralIdempotents)]

/-- Generic-fiber form of `centralLift_smul_blockIdempotent` in $K[G]$. -/
theorem mapRingHom_centralLift_smul_blockIdempotent (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (B
    : {b : F[G] // Ring.IsBlockIdempotent b}) : mapRingHom G (algebraMap R K) (centralLift hπ_surj
    hπ_ker (lam • B).2.mem_centralIdempotents) = blockTwist ((Units.map (algebraMap R K : R →*
    K)).comp lam.lift) (mapRingHom G (algebraMap R K) (centralLift hπ_surj hπ_ker
    B.2.mem_centralIdempotents)) := by
  rw [centralLift_smul_blockIdempotent, mapRingHom_blockTwist_comp]
end LinearBrauerChar
section ModularFamily
variable {I : Type*} (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)] (hSnoniso :
  Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j)) (hSexhaustive : IsExhaustiveSimpleFamily
  S)
/-- **Modular simple-index permutation** induced by $\lambda \in \mathrm{LBr}(G)$ on `S`. -/
noncomputable def smulSimpleIndexEquiv (lam : LinearBrauerChar p K G hπ_surj hπ_ker) : Equiv.Perm I
    := charTwistSimpleIndexEquiv S hSnoniso hSexhaustive (linearBrauerCharEquiv hπ_surj hπ_ker lam)

theorem smulSimpleIndexEquiv_def (lam : LinearBrauerChar p K G hπ_surj hπ_ker) :
    smulSimpleIndexEquiv S hSnoniso hSexhaustive lam = charTwistSimpleIndexEquiv S hSnoniso
    hSexhaustive (linearBrauerCharEquiv hπ_surj hπ_ker lam) := (rfl)

@[simp] theorem smulSimpleIndexEquiv_eq_iff (lam : LinearBrauerChar p K G hπ_surj hπ_ker) {i j : I}
    : smulSimpleIndexEquiv S hSnoniso hSexhaustive lam i = j ↔ Nonempty ((charTwistFG
    (linearBrauerCharEquiv hπ_surj hπ_ker lam) (S i) : Type u) ≃ₗ[F[G]] S j) :=
    charTwistSimpleIndexEquiv_eq_iff S hSnoniso hSexhaustive (linearBrauerCharEquiv hπ_surj hπ_ker
    lam)

@[simp] theorem brauerCharacter_smulSimpleIndexEquiv (lam : LinearBrauerChar p K G hπ_surj hπ_ker)
    (i : I) : brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S (smulSimpleIndexEquiv S hSnoniso
    hSexhaustive lam i)) = ⇑lam * brauerCharacter hπ_surj hπ_ker (S i) := by
  ext g; rw [smulSimpleIndexEquiv_def, ← brauerCharacter_congr hπ_surj hπ_ker
    (charTwistSimpleIndexLinearEquiv S hSnoniso hSexhaustive (linearBrauerCharEquiv hπ_surj hπ_ker
      lam) i), brauerCharacter_charTwistFG, Pi.mul_apply, ← lam.lift_def,
    lam.algebraMap_lift_pRegular]

theorem smulSimpleIndexEquiv_eq_iff_brauerCharacter_eq [CharZero K] (lam : LinearBrauerChar p K G
    hπ_surj hπ_ker) {i j : I} : smulSimpleIndexEquiv S hSnoniso hSexhaustive lam i = j ↔
    brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S j) = ⇑lam * brauerCharacter hπ_surj hπ_ker
    (S i) := by
  rw [smulSimpleIndexEquiv_eq_iff, nonempty_linearEquiv_iff_brauerCharacter_eq (p := p) (K := K)
    hπ_surj hπ_ker, eq_comm, funext_iff, funext_iff]
  exact forall_congr' fun g ↦ by
    rw [brauerCharacter_charTwistFG, Pi.mul_apply, ← lam.lift_def, lam.algebraMap_lift_pRegular]

/-- **Bijection $\mathrm{IBr}(B) \simeq \mathrm{IBr}(\lambda \cdot B)$** for a modular block $B$. -/
noncomputable def smulBlockSimpleIndexEquiv (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (B : {b :
    F[G] // Ring.IsBlockIdempotent b}) : {i : I // BelongsToBlock B.1 (S i)} ≃ {i : I //
    BelongsToBlock (lam • B).1 (S i)} :=
  (smulSimpleIndexEquiv S hSnoniso hSexhaustive lam).subtypeEquiv fun i ↦ by
    rw [LinearBrauerChar.coe_smul_blockIdempotent, smulSimpleIndexEquiv_def,
      belongsToBlock_blockTwist_charTwistSimpleIndexEquiv_iff]

@[simp, grind =] theorem coe_smulBlockSimpleIndexEquiv_apply (lam : LinearBrauerChar p K G hπ_surj
    hπ_ker) (B : {b : F[G] // Ring.IsBlockIdempotent b}) (x : {i : I // BelongsToBlock B.1 (S i)}) :
    (smulBlockSimpleIndexEquiv S hSnoniso hSexhaustive lam B x).1 = smulSimpleIndexEquiv S hSnoniso
    hSexhaustive lam x.1 := (rfl)

@[simp, grind =] theorem coe_smulBlockSimpleIndexEquiv_symm_apply (lam : LinearBrauerChar p K G
    hπ_surj hπ_ker) (B : {b : F[G] // Ring.IsBlockIdempotent b}) (y : {i : I // BelongsToBlock (lam
    • B).1 (S i)}) : ((smulBlockSimpleIndexEquiv S hSnoniso hSexhaustive lam B).symm y).1 =
    (smulSimpleIndexEquiv S hSnoniso hSexhaustive lam).symm y.1 := (rfl)

/-- **Projective character under `smulSimpleIndexEquiv`**: $\Phi_{e(i)} = \hat{\lambda} \Phi_i$. -/
theorem projectiveModuleCharacter_smulSimpleIndexEquiv {P : I → (finiteProjectiveModules
    F[G]).FullSubcategory} {f : ∀ m, (P m).obj →ₗ[F[G]] S m} (hf : ∀ m, IsProjectiveCover (f m))
    (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (i : I) (g : G) :
    projectiveModuleCharacter (K := K)
    hπ_surj hπ_ker (P (smulSimpleIndexEquiv S hSnoniso hSexhaustive lam i)) g = algebraMap R K
    ((lam.lift g : Rˣ) : R) * projectiveModuleCharacter hπ_surj hπ_ker (P i) g := by
  obtain ⟨eP⟩ := nonempty_charTwistProj_linearEquiv_charTwistSimpleIndexEquiv S hSnoniso
    hSexhaustive hf (linearBrauerCharEquiv hπ_surj hπ_ker lam) i
  rw [smulSimpleIndexEquiv_def, projectiveModuleCharacter_def, ← ExactK0.of_congr.{u} (E :=
    finiteProjectiveModulesExactStructure F[G]) (ObjectProperty.isoMk _ eP.toModuleIso), ←
    projectiveModuleCharacter_def, projectiveModuleCharacter_charTwistProj (p := p) hπ_surj hπ_ker,
    lam.lift_def]

@[simp] theorem finrank_smulSimpleIndexEquiv (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (i : I) :
    Module.finrank F (S (smulSimpleIndexEquiv S hSnoniso hSexhaustive lam i)).obj = Module.finrank F
    (S i).obj := finrank_charTwistSimpleIndexEquiv S hSnoniso hSexhaustive (linearBrauerCharEquiv
    hπ_surj hπ_ker lam) i

private theorem projectiveModuleCharacter_smulSimpleIndexEquiv_comp
    {P : I → (finiteProjectiveModules
    F[G]).FullSubcategory} {f : ∀ m, (P m).obj →ₗ[F[G]] S m} (hf : ∀ m, IsProjectiveCover (f m))
    (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (m : I) :
    projectiveModuleCharacter (K := K) hπ_surj
    hπ_ker (P (smulSimpleIndexEquiv S hSnoniso hSexhaustive lam m)) ∘ Subtype.val = ⇑lam *
    (projectiveModuleCharacter hπ_surj hπ_ker (P m) ∘ Subtype.val) :=
  funext fun g ↦ by
    rw [Function.comp_apply, projectiveModuleCharacter_smulSimpleIndexEquiv S hSnoniso
      hSexhaustive hf, lam.algebraMap_lift_pRegular, Pi.mul_apply, Function.comp_apply]
end ModularFamily
/-- **Cartan matrix invariance under `smulSimpleIndexEquiv`**: $C_{e(i), e(j)} = C_{i, j}$. -/
theorem cartanMatrix_smulSimpleIndexEquiv [IsArtinianRing F[G]] {I : Type*} [Fintype I] (P : I →
    (finiteProjectiveModules F[G]).FullSubcategory) (S : I → FGModuleCat.{u} F[G]) [∀ i,
    IsSimpleModule F[G] (S i)] (hind : ∀ i, IsIndecomposableModule F[G] (P i).obj) (hPnoniso :
    Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[F[G]] ↥(P j).obj)) (hPexhaustive :
    IsExhaustiveIndecomposableProjectiveFamily P) (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i :
    Type u) ≃ₗ[F[G]] S j)) (hSexhaustive : IsExhaustiveSimpleFamily S) {f : ∀ m, (P m).obj →ₗ[F[G]]
    S m} (hf : ∀ m, IsProjectiveCover (f m)) (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (i j : I)
    : cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive (smulSimpleIndexEquiv S
    hSnoniso hSexhaustive lam i) (smulSimpleIndexEquiv S hSnoniso hSexhaustive lam j) = cartanMatrix
    P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j := by
  let χ := linearBrauerCharEquiv hπ_surj hπ_ker lam
  obtain ⟨ePj⟩ := nonempty_charTwistProj_linearEquiv_charTwistSimpleIndexEquiv S hSnoniso
    hSexhaustive hf χ j
  have : Module.Finite F[G] (P j).obj := (finiteProjectiveModules_iff.mp (P j).2).1
  have htw : cartanMap F[G] (ExactK0.of.{u} (charTwistProj χ (P j))) =
      ExactK0.of (charTwistFG χ (FGModuleCat.of F[G] (P j).obj)) := by
    rw [cartanMap_of]; congr 1; exact fgModuleCat_of_charTwistProj χ (P j)
  rw [cartanMatrix_apply_eq_projectiveSimplePairing, projectiveSimplePairing_of_left,
    smulSimpleIndexEquiv_def, ← ExactK0.of_congr.{u} (E := finiteProjectiveModulesExactStructure
    F[G]) (ObjectProperty.isoMk _ ePj.toModuleIso), htw, exactK0_of_charTwistFG,
    jordanHolderCoordinate_ofLinearCharacter_mul, cartanMatrix_apply_eq_projectiveSimplePairing,
    projectiveSimplePairing_of_left, cartanMap_of]
section OrdinaryFamily
variable {J : Type*} (V : J → FGModuleCat.{u} K[G]) [∀ r, IsSimpleModule K[G] (V r)] (hVnoniso :
  Pairwise fun r s ↦ IsEmpty ((V r : Type u) ≃ₗ[K[G]] V s)) (hVexhaustive : IsExhaustiveSimpleFamily
  V)
/-- **Ordinary irreducible-index permutation** induced by $\lambda \in \mathrm{LBr}(G)$ on `V`. -/
noncomputable def smulOrdinaryIndexEquiv (lam : LinearBrauerChar p K G hπ_surj hπ_ker) : Equiv.Perm
    J := charTwistSimpleIndexEquiv V hVnoniso hVexhaustive ((Units.map (algebraMap R K : R →*
    K)).comp lam.lift)

theorem smulOrdinaryIndexEquiv_def (lam : LinearBrauerChar p K G hπ_surj hπ_ker) :
    smulOrdinaryIndexEquiv V hVnoniso hVexhaustive lam = charTwistSimpleIndexEquiv V hVnoniso
    hVexhaustive ((Units.map (algebraMap R K : R →* K)).comp lam.lift) := (rfl)

/-- **Bijection $\mathrm{Irr}(B) \simeq \mathrm{Irr}(\lambda \cdot B)$** on lifted blocks. -/
noncomputable def smulBlockOrdinaryIndexEquiv (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (B : {b
    : F[G] // Ring.IsBlockIdempotent b}) : {r : J // BelongsToBlock (mapRingHom G (algebraMap R K)
    (centralLift hπ_surj hπ_ker B.2.mem_centralIdempotents)) (V r)} ≃ {r : J // BelongsToBlock
    (mapRingHom G (algebraMap R K) (centralLift hπ_surj hπ_ker (lam • B).2.mem_centralIdempotents))
    (V r)} :=
  (smulOrdinaryIndexEquiv V hVnoniso hVexhaustive lam).subtypeEquiv fun r ↦ by
    rw [lam.mapRingHom_centralLift_smul_blockIdempotent B, smulOrdinaryIndexEquiv_def,
      belongsToBlock_blockTwist_charTwistSimpleIndexEquiv_iff]

@[simp, grind =] theorem coe_smulBlockOrdinaryIndexEquiv_apply (lam : LinearBrauerChar p K G hπ_surj
    hπ_ker) (B : {b : F[G] // Ring.IsBlockIdempotent b}) (x : {r : J // BelongsToBlock (mapRingHom G
    (algebraMap R K) (centralLift hπ_surj hπ_ker B.2.mem_centralIdempotents)) (V r)}) :
    (smulBlockOrdinaryIndexEquiv V hVnoniso hVexhaustive lam B x).1 = smulOrdinaryIndexEquiv V
    hVnoniso hVexhaustive lam x.1 := (rfl)

@[simp, grind =] theorem coe_smulBlockOrdinaryIndexEquiv_symm_apply (lam : LinearBrauerChar p K G
    hπ_surj hπ_ker) (B : {b : F[G] // Ring.IsBlockIdempotent b}) (y : {r : J // BelongsToBlock
    (mapRingHom G (algebraMap R K) (centralLift hπ_surj hπ_ker (lam • B).2.mem_centralIdempotents))
    (V r)}) : ((smulBlockOrdinaryIndexEquiv V hVnoniso hVexhaustive lam B).symm y).1 =
    (smulOrdinaryIndexEquiv V hVnoniso hVexhaustive lam).symm y.1 := (rfl)

@[simp] theorem groupAlgebraCharacterK0_smulOrdinaryIndexEquiv (lam : LinearBrauerChar p K G hπ_surj
    hπ_ker) (r : J) (g : G) : groupAlgebraCharacterK0 K G (ExactK0.of (V (smulOrdinaryIndexEquiv V
    hVnoniso hVexhaustive lam r))) g = algebraMap R K ((lam.lift g : Rˣ) : R) *
    groupAlgebraCharacterK0 K G (ExactK0.of (V r)) g := by
  let χK : G →* Kˣ := (Units.map (algebraMap R K : R →* K)).comp lam.lift
  have hK : fdRepK0RingEquiv K G (ExactK0.of (FDRep.ofLinearCharacter χK)) =
      ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter χK)) := by
    rw [FDRep.ofLinearCharacter_def, fdRepK0RingEquiv_of]; rfl
  rw [smulOrdinaryIndexEquiv_def, ← ExactK0.of_congr.{u} (ObjectProperty.isoMk _
    (charTwistSimpleIndexLinearEquiv V hVnoniso hVexhaustive χK r).toModuleIso),
    exactK0_of_charTwistFG, map_mul, Pi.mul_apply, ← hK,
    groupAlgebraCharacterK0_fdRepK0RingEquiv_of, FDRep.char_ofLinearCharacter]; rfl

@[simp] theorem finrank_smulOrdinaryIndexEquiv (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (r : J)
    : Module.finrank K (V (smulOrdinaryIndexEquiv V hVnoniso hVexhaustive lam r)).obj =
    Module.finrank K (V r).obj := finrank_charTwistSimpleIndexEquiv V hVnoniso hVexhaustive
    ((Units.map (algebraMap R K : R →* K)).comp lam.lift) r

/-- Linear Brauer character twisting preserves ordinary character degrees $\chi_r(1)$. -/
theorem groupAlgebraCharacterK0_smulOrdinaryIndexEquiv_one (lam : LinearBrauerChar p K G
    hπ_surj hπ_ker) (r : J) : groupAlgebraCharacterK0 K G (ExactK0.of (V (smulOrdinaryIndexEquiv V
    hVnoniso hVexhaustive lam r))) 1 = groupAlgebraCharacterK0 K G (ExactK0.of (V r)) 1 := by
  rw [groupAlgebraCharacterK0_smulOrdinaryIndexEquiv, map_one, Units.val_one, map_one, one_mul]
end OrdinaryFamily
private noncomputable def baseChangeLinearCharEquiv {A : Type u} [CommRing A] [Algebra R A] (ψ : G
    →* Rˣ) (χA : G →* Aˣ) (hχA : ∀ g, (χA g : A) = algebraMap R A ((ψ g : Rˣ) : R)) :
    (_root_.Representation.baseChange A (_root_.Representation.ofLinearCharacter ψ)).Equiv
    (_root_.Representation.ofLinearCharacter χA) where
  toLinearEquiv := TensorProduct.AlgebraTensorModule.rid R A A
  isIntertwining' g := TensorProduct.AlgebraTensorModule.ext fun a r ↦ by
    simp [_root_.Representation.ofLinearCharacter_apply, LinearMap.baseChange_tmul,
      Algebra.smul_def, hχA g, mul_assoc, mul_left_comm]

private theorem decompositionMapK0_charTwistFG (χ : G →* Fˣ) (W : FGModuleCat.{u} K[G]) :
    decompositionMapK0 (K := K) hπ_surj hπ_ker (ExactK0.of (charTwistFG ((Units.map (algebraMap R K
    : R →* K)).comp (henselianCharLift (p := p) hπ_surj hπ_ker χ)) W)) = ExactK0.of (asModuleFG
    (_root_.Representation.ofLinearCharacter χ)) * decompositionMapK0 (K := K) hπ_surj hπ_ker
    (ExactK0.of W) := by
  let ψ := henselianCharLift (p := p) hπ_surj hπ_ker χ
  let χK : G →* Kˣ := (Units.map (algebraMap R K : R →* K)).comp ψ
  let _ : Module.Finite F[G] (_root_.Representation.baseChange F
    (_root_.Representation.ofLinearCharacter ψ)).asModule := .of_restrictScalars_finite F F[G] _
  let _ : Module.Finite F[G] (_root_.Representation.ofLinearCharacter χ).asModule :=
    .of_restrictScalars_finite F F[G] _
  have hd : decompositionMapK0 (K := K) hπ_surj hπ_ker (ExactK0.of (asModuleFG
    (_root_.Representation.ofLinearCharacter χK))) =
      ExactK0.of (asModuleFG (_root_.Representation.ofLinearCharacter χ)) := by
    rw [decompositionMapK0_of_lattice hπ_surj hπ_ker (_root_.Representation.ofLinearCharacter χK)
      (_root_.Representation.ofLinearCharacter ψ) (baseChangeLinearCharEquiv ψ χK fun _ ↦ rfl)]
    exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv (baseChangeLinearCharEquiv ψ χ
      fun x ↦ (algebraMap_henselianCharLift (p := p) hπ_surj hπ_ker χ x).symm)).toFGModuleCatIso
  rw [exactK0_of_charTwistFG, map_mul, hd]

/-- **Decomposition matrix invariance** under linear Brauer character twisting. -/
theorem decompositionMatrix_smulOrdinaryIndexEquiv_smulSimpleIndexEquiv {J I : Type*}
    [Finite I] (V : J → FGModuleCat.{u} K[G]) [∀ r, IsSimpleModule K[G] (V r)] (hVnoniso : Pairwise
    fun r s ↦ IsEmpty ((V r : Type u) ≃ₗ[K[G]] V s)) (hVexhaustive : IsExhaustiveSimpleFamily V) (S
    : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)] (hSnoniso : Pairwise fun i j ↦
    IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j)) (hSexhaustive : IsExhaustiveSimpleFamily S) (lam :
    LinearBrauerChar p K G hπ_surj hπ_ker) (r : J) (i : I) : decompositionMatrix V S hπ_surj hπ_ker
    (smulOrdinaryIndexEquiv V hVnoniso hVexhaustive lam r) (smulSimpleIndexEquiv S hSnoniso
    hSexhaustive lam i) = decompositionMatrix V S hπ_surj hπ_ker r i := by
  let _ := Fintype.ofFinite G; let _ : IsArtinianRing F[G] := IsArtinianRing.of_finite F F[G]
  let χ := linearBrauerCharEquiv hπ_surj hπ_ker lam
  rw [decompositionMatrix_apply, smulOrdinaryIndexEquiv_def, smulSimpleIndexEquiv_def, lam.lift_def,
    ← ExactK0.of_congr.{u} (ObjectProperty.isoMk _ (charTwistSimpleIndexLinearEquiv V hVnoniso
      hVexhaustive _ r).toModuleIso), decompositionMapK0_charTwistFG (p := p) (hπ_surj := hπ_surj)
      (hπ_ker := hπ_ker) χ (V r), jordanHolderCoordinate_ofLinearCharacter_mul, ←
    decompositionMatrix_apply]
section PrincipalTwist
variable [CharZero K]
/-- **Principal-Block Twist Theorem**: if $\varphi_S = \lambda$ in $B$, $B = \lambda \cdot B_0$. -/
theorem eq_smul_principalBlockIdempotent_of_brauerCharacter_eq (B : {b : F[G] //
    Ring.IsBlockIdempotent b}) (S : FGModuleCat.{u} F[G]) [IsSimpleModule F[G] S] (lam :
    LinearBrauerChar p K G hπ_surj hπ_ker) (hB : BelongsToBlock B.1 S) (hφ : brauerCharacter (p :=
    p) (K := K) hπ_surj hπ_ker S = ⇑lam) : B = lam • ⟨principalBlockIdempotent F G,
    isBlockIdempotent_principalBlockIdempotent F G⟩ := by
  let _ := Fintype.ofFinite G; let χ := linearBrauerCharEquiv hπ_surj hπ_ker lam
  have hS : IsSimpleModule F[G] (_root_.Representation.ofLinearCharacter χ).asModule :=
    (_root_.Representation.irreducible_iff_isSimpleModule_asModule _).mp
      (_root_.Representation.isIrreducible_ofLinearCharacter χ)
  have : IsSimpleModule F[G] (asModuleFG (_root_.Representation.ofLinearCharacter χ)) := hS
  obtain ⟨e⟩ := (nonempty_linearEquiv_iff_brauerCharacter_eq (p := p) (K := K) hπ_surj hπ_ker S
    (asModuleFG (_root_.Representation.ofLinearCharacter χ))).mpr <| by
    rw [hφ, ← LinearBrauerChar.coe_ofLinearCharacter, ofLinearCharacter_linearBrauerCharEquiv]
  exact Subtype.ext (eq_blockTwist_principalBlockIdempotent_of_belongsToBlock_ofLinearCharacter B.2
    ((belongsToBlock_congr e).mp hB))

/-- If simple $M$ in $B$ has $\varphi_M(1) = 1$, then $B = \lambda \cdot B_0 \simeq B_0$. -/
theorem exists_eq_smul_principalBlockIdempotent_of_brauerCharacter_one_eq_one (B : {b : F[G] //
    Ring.IsBlockIdempotent b}) (M : FGModuleCat.{u} F[G]) [IsSimpleModule F[G] M] (hB :
    BelongsToBlock B.1 M) (hone : brauerCharacter (p := p) (K := K) hπ_surj hπ_ker M 1 = 1) : ∃ lam
    : LinearBrauerChar p K G hπ_surj hπ_ker, brauerCharacter hπ_surj hπ_ker M = ⇑lam ∧ B = lam •
    ⟨principalBlockIdempotent F G, isBlockIdempotent_principalBlockIdempotent F G⟩ ∧ Nonempty
    ((isBlockIdempotent_principalBlockIdempotent F G).isIdempotentElem.Corner ≃ₐ[F]
    B.2.isIdempotentElem.Corner) := by
  rcases B with ⟨b, hb⟩; let lam : LinearBrauerChar p K G hπ_surj hπ_ker := ⟨_,
    (isLinearBrauerChar_iff_exists_isSimpleModule_and_apply_one_eq_one hπ_surj hπ_ker _).mpr ⟨⟨M,
    inferInstance, rfl⟩, hone⟩⟩
  have hBeq := eq_smul_principalBlockIdempotent_of_brauerCharacter_eq ⟨b, hb⟩ M lam hB rfl
  obtain rfl : b = blockTwist (linearBrauerCharEquiv hπ_surj hπ_ker lam) (principalBlockIdempotent F
    G) := congrArg Subtype.val hBeq
  exact ⟨lam, rfl, hBeq, ⟨blockTwistCornerAlgEquiv _ (isBlockIdempotent_principalBlockIdempotent F
    G).isIdempotentElem hb.isIdempotentElem⟩⟩

/-- **Brauer character degree-$1$ block transfer equivalence** to the principal block $b_0$. -/
theorem exists_isBlockIdempotent_forall_brauerCharacter_one_eq_one_iff {I : Type*} (S : I →
    FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)] (hSexhaustive : IsExhaustiveSimpleFamily
    S) : (∃ b : F[G], Ring.IsBlockIdempotent b ∧ ∀ i : I, BelongsToBlock b (S i) → brauerCharacter
    (p := p) (K := K) hπ_surj hπ_ker (S i) 1 = 1) ↔ ∀ i : I, BelongsToBlock
    (principalBlockIdempotent F G) (S i) → brauerCharacter (p := p) (K := K) hπ_surj hπ_ker (S i) 1
    = 1 := by
  refine ⟨fun ⟨b, hb, hall⟩ i hi₀ ↦ ?_,
    fun h ↦ ⟨principalBlockIdempotent F G, isBlockIdempotent_principalBlockIdempotent F G, h⟩⟩
  obtain ⟨i₀, hi_b⟩ := exists_belongsToBlock_of_isExhaustiveSimpleFamily S hSexhaustive hb
  obtain ⟨lam, -, hBeq, -⟩ := exists_eq_smul_principalBlockIdempotent_of_brauerCharacter_one_eq_one
    (p := p) (K := K) (hπ_surj := hπ_surj) (hπ_ker := hπ_ker) ⟨b, hb⟩ (S i₀) hi_b (hall i₀ hi_b)
  obtain rfl : b = _ := congrArg Subtype.val hBeq
  obtain ⟨j, ⟨ej⟩⟩ := (isExhaustiveSimpleFamily_iff S).mp hSexhaustive
    (charTwistFG (linearBrauerCharEquiv hπ_surj hπ_ker lam) (S i)) inferInstance
  have h1 := hall j (by rw [LinearBrauerChar.coe_smul_blockIdempotent, ← belongsToBlock_congr ej,
    belongsToBlock_blockTwist_charTwistFG_iff]; exact hi₀)
  rwa [← brauerCharacter_congr hπ_surj hπ_ker ej, brauerCharacter_charTwistFG, val_one_pRegularSet,
    map_one, Units.val_one, map_one, one_mul] at h1

include p in
/-- **Ordinary character degree-$1$ block transfer equivalence** to the principal block $b_0$. -/
theorem exists_isBlockIdempotent_forall_ordinary_character_one_eq_one_iff {J : Type*} (V : J →
    FGModuleCat.{u} K[G]) [∀ r, IsSimpleModule K[G] (V r)] (hVexhaustive : IsExhaustiveSimpleFamily
    V) : (∃ (b : F[G]) (hb : Ring.IsBlockIdempotent b), ∀ r : J, BelongsToBlock (mapRingHom G
    (algebraMap R K) (centralLift hπ_surj hπ_ker hb.mem_centralIdempotents)) (V r) →
    groupAlgebraCharacterK0 K G (ExactK0.of (V r)) 1 = 1) ↔ ∀ r : J, BelongsToBlock (mapRingHom G
    (algebraMap R K) (centralLift hπ_surj hπ_ker (isBlockIdempotent_principalBlockIdempotent F
    G).mem_centralIdempotents)) (V r) → groupAlgebraCharacterK0 K G (ExactK0.of (V r)) 1 = 1 := by
  have hdeg (M : FGModuleCat.{u} K[G]) : groupAlgebraCharacterK0 K G (ExactK0.of M) 1 = 1 ↔
      Module.finrank K M.obj = 1 := by
    rw [groupAlgebraCharacterK0_apply_one, finrankK0_of, Int.cast_natCast, Nat.cast_eq_one]
  refine ⟨fun ⟨b, hb, hall⟩ r hr₀ ↦ (hdeg (V r)).mpr ?_,
    fun h ↦ ⟨principalBlockIdempotent F G, isBlockIdempotent_principalBlockIdempotent F G, h⟩⟩
  refine (exists_isBlockIdempotent_forall_ordinary_finrank_eq_one_iff hπ_surj hπ_ker p).mp
    ⟨b, hb, fun W _ _ _ _ hsimp hW ↦ ?_⟩ (V r).obj inferInstance hr₀
  let _ := Fintype.ofFinite G; have : Module.Finite K K[G] := .of_basis (basis G K)
  have := IsSimpleModule.nontrivial K[G] W; obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have : Module.Finite K[G] W := ⟨⟨{w}, by
    simpa using (eq_bot_or_eq_top (Submodule.span K[G] {w})).resolve_left fun hb0 ↦
      hw ((Submodule.mem_bot K[G]).mp (hb0 ▸ Submodule.mem_span_singleton_self w))⟩⟩
  obtain ⟨r', ⟨er'⟩⟩ := (isExhaustiveSimpleFamily_iff V).mp hVexhaustive (FGModuleCat.of K[G] W)
    hsimp
  exact (er'.restrictScalars K).finrank_eq.trans ((hdeg (V r')).mp (hall r' ((belongsToBlock_congr
    er').mp hW)))
end PrincipalTwist
end FiniteGroupPModular
section FintypeGroupPModular
variable [Fintype G] {I : Type*} (S : I → FGModuleCat.{u} F[G]) [∀ i, IsSimpleModule F[G] (S i)]
  (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[F[G]] S j)) (hSexhaustive :
  IsExhaustiveSimpleFamily S)
/-- `smulSimpleIndexEquiv` preserves `pRegularPairing` of Brauer characters. -/
theorem pRegularPairing_brauerCharacter_smulSimpleIndexEquiv (lam : LinearBrauerChar p K G
    hπ_surj hπ_ker) (i j : I) : pRegularPairing p K G (brauerCharacter hπ_surj hπ_ker (S
    (smulSimpleIndexEquiv S hSnoniso hSexhaustive lam i))) (brauerCharacter hπ_surj hπ_ker (S
    (smulSimpleIndexEquiv S hSnoniso hSexhaustive lam j))) = pRegularPairing p K G (brauerCharacter
    hπ_surj hπ_ker (S i)) (brauerCharacter hπ_surj hπ_ker (S j)) := by
  rw [brauerCharacter_smulSimpleIndexEquiv, brauerCharacter_smulSimpleIndexEquiv,
    pRegularPairing_linearBrauerChar_mul]

/-- `smulSimpleIndexEquiv` preserves `pRegularPairing` of projective characters on $G^0$. -/
theorem pRegularPairing_projectiveModuleCharacter_smulSimpleIndexEquiv
    {P : I → (finiteProjectiveModules
    F[G]).FullSubcategory} {f : ∀ m, (P m).obj →ₗ[F[G]] S m} (hf : ∀ m, IsProjectiveCover (f m))
    (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (i j : I) : pRegularPairing p K G
    (projectiveModuleCharacter hπ_surj hπ_ker
      (P (smulSimpleIndexEquiv S hSnoniso hSexhaustive lam i)) ∘
    Subtype.val) (projectiveModuleCharacter hπ_surj hπ_ker (P (smulSimpleIndexEquiv S hSnoniso
    hSexhaustive lam j)) ∘ Subtype.val) = pRegularPairing p K G
    (projectiveModuleCharacter hπ_surj hπ_ker
    (P i) ∘ Subtype.val) (projectiveModuleCharacter hπ_surj hπ_ker (P j) ∘ Subtype.val) := by
  rw [projectiveModuleCharacter_smulSimpleIndexEquiv_comp S hSnoniso hSexhaustive hf,
    projectiveModuleCharacter_smulSimpleIndexEquiv_comp S hSnoniso hSexhaustive hf,
    pRegularPairing_linearBrauerChar_mul]

/-- `smulSimpleIndexEquiv` preserves `pRegularPairing` between Brauer and projective characters. -/
theorem pRegularPairing_brauerCharacter_projectiveModuleCharacter_smulSimpleIndexEquiv {P : I →
    (finiteProjectiveModules F[G]).FullSubcategory} {f : ∀ m, (P m).obj →ₗ[F[G]] S m} (hf : ∀ m,
    IsProjectiveCover (f m)) (lam : LinearBrauerChar p K G hπ_surj hπ_ker) (i j : I) :
    pRegularPairing p K G (brauerCharacter hπ_surj hπ_ker (S (smulSimpleIndexEquiv S hSnoniso
    hSexhaustive lam i))) (projectiveModuleCharacter hπ_surj hπ_ker
    (P (smulSimpleIndexEquiv S hSnoniso
    hSexhaustive lam j)) ∘ Subtype.val) = pRegularPairing p K G (brauerCharacter hπ_surj hπ_ker (S
    i)) (projectiveModuleCharacter hπ_surj hπ_ker (P j) ∘ Subtype.val) := by
  rw [brauerCharacter_smulSimpleIndexEquiv,
    projectiveModuleCharacter_smulSimpleIndexEquiv_comp S hSnoniso
    hSexhaustive hf, pRegularPairing_linearBrauerChar_mul]

/-- `smulOrdinaryIndexEquiv` preserves the ordinary character inner product on $G$. -/
theorem sum_groupAlgebraCharacterK0_smulOrdinaryIndexEquiv_mul_inv {J : Type*} (V : J →
    FGModuleCat.{u} K[G]) [∀ r, IsSimpleModule K[G] (V r)] (hVnoniso : Pairwise fun r s ↦ IsEmpty
    ((V r : Type u) ≃ₗ[K[G]] V s)) (hVexhaustive : IsExhaustiveSimpleFamily V) (lam :
    LinearBrauerChar p K G hπ_surj hπ_ker) (r s : J) : (Nat.card G : K)⁻¹ * ∑ g : G,
    groupAlgebraCharacterK0 K G (ExactK0.of (V (smulOrdinaryIndexEquiv V hVnoniso hVexhaustive lam
    r))) g * groupAlgebraCharacterK0 K G (ExactK0.of (V (smulOrdinaryIndexEquiv V hVnoniso
    hVexhaustive lam s))) g⁻¹ = (Nat.card G : K)⁻¹ * ∑ g : G, groupAlgebraCharacterK0 K G
    (ExactK0.of (V r)) g * groupAlgebraCharacterK0 K G (ExactK0.of (V s)) g⁻¹ := by
  simp_rw [groupAlgebraCharacterK0_smulOrdinaryIndexEquiv, lam.lift_def]
  exact sum_henselianCharLift_mul_inv hπ_surj hπ_ker (linearBrauerCharEquiv hπ_surj hπ_ker lam) _ _
end FintypeGroupPModular
end PModularShared
/-! ### 4. `[Nontrivial]` Triadic $C_2$ Block-Twist Separation Witness -/
section TriadicBlockTwistWitness
/-- Local $\mathbb{Z}_3$-algebra structure on $\mathbb{F}_3$ via `PadicInt.toZMod`. -/
noncomputable local instance instAlgebraPadicIntThreeZModThree : Algebra ℤ_[3] (ZMod 3) :=
  (PadicInt.toZMod (p := 3)).toAlgebra

/-- **`[Nontrivial]` triadic $C_2$ witness**: `cyclicTwoSignZModThree` swaps $b_0$ and $1 - b_0$. -/
theorem triadic_cyclicTwo_blockTwist_principalBlockIdempotent_witness :
    let G := Multiplicative (ZMod 2); let b₀ := principalBlockIdempotent (ZMod 3) G
    Nontrivial G ∧ Ring.IsBlockIdempotent (1 - b₀) ∧ 1 - b₀ ≠ b₀ ∧ blockTwist
      cyclicTwoSignZModThree b₀ = 1 - b₀ ∧ blockTwist cyclicTwoSignZModThree (1 - b₀) = b₀ ∧
      (LinearBrauerChar.ofLinearCharacter (p := 3) (K := ℚ_[3]) (ZMod.ringHom_surjective
        (PadicInt.toZMod (p := 3))) PadicInt.ker_toZMod cyclicTwoSignZModThree •
        (⟨b₀, isBlockIdempotent_principalBlockIdempotent (ZMod 3) G⟩ :
          {b : (ZMod 3)[G] // Ring.IsBlockIdempotent b})).1 = 1 - b₀ := by
  let G := Multiplicative (ZMod 2); let g₁ : G := Multiplicative.ofAdd (1 : ZMod 2)
  set b₀ := principalBlockIdempotent (ZMod 3) G
  obtain ⟨hg_cases, hg₁_sq, hg₁_ne⟩ :
    (∀ g : G, g = 1 ∨ g = g₁) ∧ g₁ * g₁ = 1 ∧ (1 : G) ≠ g₁ := by decide
  let a : ZMod 3 := b₀.coeff 1; let c : ZMod 3 := b₀.coeff g₁
  have hb₀_decomp : b₀ = single 1 a + single g₁ c := by
    ext g; rcases hg_cases g with rfl | rfl <;> simp [a, c, coeff_single, g₁, hg₁_ne, hg₁_ne.symm]
  have hmul : (single (1 : G) a + single g₁ c) * (single 1 a + single g₁ c) = b₀ := by
    rw [← hb₀_decomp, (isBlockIdempotent_principalBlockIdempotent (ZMod 3) G).isIdempotentElem.eq]
  have ha_sq : a * a + c * c = a := by
    simpa [a, add_mul, mul_add, single_mul_single, hg₁_sq, coeff_single, g₁, hg₁_ne, hg₁_ne.symm,
      add_assoc] using congrArg (fun z : (ZMod 3)[G] ↦ z.coeff 1) hmul
  have haug : a + c = 1 := by
    have h : MonoidAlgebra.augmentation (ZMod 3) G b₀ = 1 :=
      augmentation_principalBlockIdempotent (ZMod 3) G
    rwa [hb₀_decomp, map_add, MonoidAlgebra.augmentation_single, MonoidAlgebra.augmentation_single]
      at h
  have hnot10 : ¬ (a = 1 ∧ c = 0) := fun ⟨ha1, hc0⟩ ↦
    principalBlockIdempotent_zmod_three_zmod_two_ne_one.2.2 (by
      change b₀ = 1; rw [hb₀_decomp, ha1, hc0, single_zero, add_zero, one_def])
  obtain ⟨ha2, hc2⟩ := (by decide : ∀ x y : ZMod 3, x * x + y * y = x → x + y = 1 → ¬ (x = 1 ∧ y =
    0) → x = 2 ∧ y = 2) a c ha_sq haug hnot10
  have hb₀_eq : b₀ = single 1 2 + single g₁ 2 := by rw [hb₀_decomp, ha2, hc2]
  have hsub_eq : 1 - b₀ = single 1 2 + single g₁ 1 := by
    rw [hb₀_eq, sub_eq_iff_eq_add, one_def, add_add_add_comm, ← single_add, ← single_add,
      (by decide : (2 : ZMod 3) + 2 = 1), (by decide : (1 : ZMod 3) + 2 = 0), single_zero, add_zero]
  have hs : cyclicTwoSignZModThree g₁ = -1 := Units.ext <| by
    have hred := algebraMap_henselianCharLift (p := 3) (R := ℤ_[3]) (ZMod.ringHom_surjective
      (PadicInt.toZMod (p := 3))) PadicInt.ker_toZMod cyclicTwoSignZModThree g₁
    rwa [dyadic_vs_triadic_cyclicTwo_linearBrauerChar_witness.2.2.2.2.2.1, map_neg, map_one,
      eq_comm] at hred
  have htw_b₀ : blockTwist cyclicTwoSignZModThree b₀ = 1 - b₀ := by
    rw [hsub_eq, hb₀_eq, map_add, blockTwist_single, blockTwist_single, map_one, inv_one,
      Units.val_one, one_mul, hs]
    exact congrArg (single 1 2 + single g₁ ·) (by decide : (((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod
      3) * 2 = 1)
  have hsign_sq : cyclicTwoSignZModThree * cyclicTwoSignZModThree = 1 :=
    MonoidHom.ext fun g ↦ by rcases hg_cases g with rfl | rfl <;> simp [hs]
  have hne : 1 - b₀ ≠ b₀ := fun h ↦ (by decide : (1 : ZMod 3) ≠ 2) <| by
    simpa [coeff_single, g₁, hg₁_ne] using
      congrArg (fun z : (ZMod 3)[G] ↦ z.coeff g₁) (hsub_eq.symm.trans (h.trans hb₀_eq))
  refine ⟨⟨⟨1, g₁, hg₁_ne⟩⟩, htw_b₀ ▸ (isBlockIdempotent_principalBlockIdempotent (ZMod 3)
    G).blockTwist cyclicTwoSignZModThree, hne, htw_b₀, by
      rw [← htw_b₀]; exact blockTwist_involutive hsign_sq b₀, ?_⟩
  rw [LinearBrauerChar.ofLinearCharacter_smul_blockIdempotent, coe_smul_blockIdempotent, htw_b₀]
end TriadicBlockTwistWitness
end TauCeti
end
