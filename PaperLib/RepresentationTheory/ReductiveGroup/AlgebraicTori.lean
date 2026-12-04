module

public import PaperLib.RepresentationTheory.GaloisLattice.Category
public import TauCeti.Algebra.AlgebraicGroup.Torus.Cocharacter.Equivalence

import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Faithful
import TauCeti.Algebra.Bialgebra.GaloisDescent
import TauCeti.Algebra.Bialgebra.GroupLike.Lift
import TauCeti.Algebra.Bialgebra.GroupLike.ScalarTower
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Algebraic Tori and Arbitrary-Field Galois Character Duality

Galois lattice `k`-rank, anisotropy, maximal split and anisotropic lattice quotients,
separable-closure splitting of finite-type multiplicative-type group schemes, and arbitrary-field
character and cocharacter categorical equivalences for algebraic tori under standard Lean axioms.

## Main declarations

- `TauCeti.GaloisLatticeCat.fixedSubrepresentation`,
  `TauCeti.GaloisLatticeCat.fixedSublattice`, `TauCeti.GaloisLatticeCat.kRank`,
  `TauCeti.GaloisLatticeCat.IsAnisotropic`, `TauCeti.GaloisLatticeCat.dualFixedAnnihilator`,
  `TauCeti.GaloisLatticeCat.maximalSplitQuotient`,
  `TauCeti.GaloisLatticeCat.maximalAnisotropicQuotient`: `Γ_k`-fixed sublattices, `k`-rank,
  anisotropy, and maximal split and anisotropic lattice quotients.
- `TauCeti.TorusCommHopfAlgCat.rank`, `TauCeti.TorusCommHopfAlgCat.kRank`,
  `TauCeti.TorusCommHopfAlgCat.IsAnisotropic`: geometric rank, `k`-rank, and `k`-anisotropy of an
  algebraic `k`-torus.
- `HopfAlgebra.groupLikeSpanned_baseChange_separableClosure`,
  `HopfAlgebra.existsUnique_geometricCharacterMap_eq_of_multiplicativeType`,
  `HopfAlgebra.geometricCharacterRepresentationMap_surjective_of_multiplicativeType`,
  `HopfAlgebra.torusCharacterLatticeFunctor_full`,
  `HopfAlgebra.torusCharacterLatticeFunctor_isEquivalence`,
  `HopfAlgebra.torusCocharacterLatticeFunctor_isEquivalence`: separable-closure splitting of
  multiplicative-type groups and arbitrary-field character and cocharacter equivalences for tori.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

/-! ### 1. Galois Lattice `k`-Rank, Anisotropy, and Torus Rank Definitions -/

namespace TauCeti.GaloisLatticeCat

open TauCeti

universe u
variable {k : Type u} [Field k]

private theorem finrank_int_congr' {V : Type*} [AddCommGroup V] (m₁ m₂ : Module ℤ V) :
    @Module.finrank ℤ V _ _ m₁ = @Module.finrank ℤ V _ _ m₂ := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _; rfl

private theorem hsmul_int_eq {M : GaloisLatticeCat k} (n : ℤ) (x : M.obj) :
    @HSMul.hSMul ℤ M.obj M.obj (@instHSMul ℤ M.obj M.obj.hV2.toSMul) n x = n • x := by
  obtain ⟨@⟨MV, hMV1, hMV2, _⟩, _⟩ := M
  obtain rfl : hMV2 = AddCommGroup.toIntModule MV := Subsingleton.elim _ _; rfl

private theorem with_std_module (P : GaloisLatticeCat k → Prop)
    (h : ∀ (V : Type u) [AddCommGroup V] (ρ : Representation ℤ (Field.absoluteGaloisGroup k) V)
      (hM : galoisLatticeProperty k (Rep.of ρ)), P ⟨Rep.of ρ, hM⟩)
    (M : GaloisLatticeCat k) : P M := by
  rcases M with ⟨@⟨V, hV1, hV2, ρ⟩, hM⟩
  obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  exact h V ρ hM

/-- The `Γ_k`-fixed subrepresentation `M^{Γ_k}` of an integral Galois lattice `M`. -/
noncomputable def fixedSubrepresentation (M : GaloisLatticeCat k) :
    Subrepresentation M.obj.ρ where
  toSubmodule := M.obj.ρ.invariants
  apply_mem_toSubmodule σ {x} hx := (M.obj.ρ.mem_invariants (M.obj.ρ σ x)).mpr fun τ ↦ by
    have hτ := (M.obj.ρ.mem_invariants x).mp hx (τ * σ)
    rw [map_mul, mul_apply_eq_comp] at hτ
    exact hτ.trans ((M.obj.ρ.mem_invariants x).mp hx σ).symm

/-- Underlying `ℤ`-submodule of `fixedSubrepresentation M`. -/
@[simp, grind =]
theorem fixedSubrepresentation_toSubmodule (M : GaloisLatticeCat k) :
    (fixedSubrepresentation M).toSubmodule = M.obj.ρ.invariants := by rw [fixedSubrepresentation]

/-- Membership in `fixedSubrepresentation M` is pointwise `Γ_k`-invariance. -/
@[simp, grind =]
theorem mem_fixedSubrepresentation_iff (M : GaloisLatticeCat k) (x : M.obj) :
    x ∈ fixedSubrepresentation M ↔
      ∀ σ : Field.absoluteGaloisGroup k, M.obj.ρ σ x = x := by
  rw [← Subrepresentation.mem_toSubmodule, fixedSubrepresentation_toSubmodule]
  exact M.obj.ρ.mem_invariants x

/-- The `Γ_k`-fixed subrepresentation `M^{Γ_k}` is saturated in `M` as `M` is `ℤ`-torsion-free. -/
instance instIsSaturatedFixedSubrepresentation (M : GaloisLatticeCat k) :
    (fixedSubrepresentation M).IsSaturated := by
  refine with_std_module (fun N ↦ (fixedSubrepresentation N).IsSaturated) (fun V _ ρ hM ↦ ?_) M
  let _ : Module.Free ℤ V := instModuleFree k ⟨Rep.of ρ, hM⟩
  rw [Subrepresentation.isSaturated_iff_smul_mem]; intro n hn x hnx
  rw [mem_fixedSubrepresentation_iff] at hnx ⊢
  intro σ; exact smul_right_injective V hn ((map_smul (ρ σ) n x).symm.trans (hnx σ))

/-- The `k`-rational sublattice `M^{Γ_k}` packaged as a split object of `GaloisLatticeCat k`. -/
noncomputable abbrev fixedSublattice (M : GaloisLatticeCat k) : GaloisLatticeCat k :=
  M.subrepresentation (fixedSubrepresentation M)

/-- `fixedSublattice M` carries the trivial `Γ_k`-action. -/
instance instIsSplitFixedSublattice (M : GaloisLatticeCat k) : IsSplit (fixedSublattice M) := by
  rw [isSplit_iff]; intro σ; apply DFunLike.ext; rintro ⟨x, hx⟩
  exact Subtype.ext ((mem_fixedSubrepresentation_iff M x).mp
    (Subrepresentation.mem_toSubmodule.mp hx) σ)

/-- The **`k`-rank** `rk_k(M) = rk_ℤ(M^{Γ_k})` of an integral Galois lattice `M`. -/
noncomputable def kRank (M : GaloisLatticeCat k) : ℕ :=
  Module.finrank ℤ M.obj.ρ.invariants

/-- Unfolded definition of `GaloisLatticeCat.kRank`. -/
theorem kRank_def (M : GaloisLatticeCat k) : kRank M = Module.finrank ℤ M.obj.ρ.invariants := by
  rw [kRank]

/-- An integral Galois lattice `M` is **`k`-anisotropic** when `M^{Γ_k} = 0` (`kRank M = 0`). -/
class IsAnisotropic (M : GaloisLatticeCat k) : Prop where
  /-- Every `Γ_k`-invariant vector in `M` is zero. -/
  invariants_eq_bot : M.obj.ρ.invariants = ⊥

/-- Unfolded definition of `GaloisLatticeCat.IsAnisotropic`. -/
theorem isAnisotropic_def (M : GaloisLatticeCat k) :
    IsAnisotropic M ↔ M.obj.ρ.invariants = ⊥ :=
  ⟨fun h ↦ h.invariants_eq_bot, fun h ↦ ⟨h⟩⟩

/-- `kRank M ≤ rk_ℤ(M)` for every integral Galois lattice `M`. -/
theorem kRank_le_finrank (M : GaloisLatticeCat k) : kRank M ≤ Module.finrank ℤ M.obj := by
  have h := M.finrank_eq_add_finrank_quotient (fixedSubrepresentation M)
  rw [fixedSubrepresentation_toSubmodule] at h
  rw [kRank_def, h, finrank_int_congr' _ M.obj.ρ.invariants.module]
  exact Nat.le_add_right _ _

/-- `M` is `k`-anisotropic if and only if `kRank M = 0`. -/
@[simp, grind =]
theorem isAnisotropic_iff_kRank_eq_zero (M : GaloisLatticeCat k) :
    IsAnisotropic M ↔ kRank M = 0 := by
  refine with_std_module (fun N ↦ IsAnisotropic N ↔ kRank N = 0) (fun V _ ρ hM ↦ ?_) M
  let L : GaloisLatticeCat k := ⟨Rep.of ρ, hM⟩
  let _ : Module.Free ℤ V := instModuleFree k L
  let _ : Module.Finite ℤ V := instModuleFinite k L
  let _ : Module.Free ℤ ρ.invariants := ρ.invariants.free_of_isPrincipalIdealRing
  rw [isAnisotropic_def, kRank_def]
  change ρ.invariants = ⊥ ↔
    @Module.finrank ℤ ρ.invariants _ _ (AddCommGroup.toIntModule ρ.invariants) = 0
  rw [finrank_int_congr' _ ρ.invariants.module]
  refine ⟨fun h ↦ by rw [h, finrank_bot], fun h ↦ ?_⟩
  have hsub : Subsingleton ρ.invariants := (Module.finrank_zero_iff (R := ℤ)).mp h
  exact (Submodule.eq_bot_iff _).mpr fun x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0)

/-- Anisotropy transfers across isomorphisms in `GaloisLatticeCat k`. -/
theorem isAnisotropic_of_iso {M N : GaloisLatticeCat k} (e : M ≅ N) (hM : IsAnisotropic M) :
    IsAnisotropic N := by
  rw [isAnisotropic_def] at hM ⊢
  let f := Representation.equivOfIso ((galoisLatticeProperty k).ι.mapIso e)
  refine (Submodule.eq_bot_iff _).mpr fun y hy ↦ f.symm.toLinearEquiv.injective ?_
  rw [map_zero]
  have hx : f.symm.toLinearEquiv y ∈ M.obj.ρ.invariants :=
    (M.obj.ρ.mem_invariants _).mpr fun σ ↦ by
      have hint := Representation.IntertwiningMap.isIntertwining _ _ f.symm.toIntertwiningMap σ y
      rw [Representation.Equiv.coe_toIntertwiningMap] at hint
      exact hint.symm.trans (congrArg f.symm.toLinearEquiv ((N.obj.ρ.mem_invariants y).mp hy σ))
  rw [hM] at hx; exact hx

/-- `M` is `k`-split if and only if `kRank M = rk_ℤ(M)`. -/
theorem isSplit_iff_kRank_eq_finrank (M : GaloisLatticeCat k) :
    IsSplit M ↔ kRank M = Module.finrank ℤ M.obj := by
  refine with_std_module (fun N ↦ IsSplit N ↔ kRank N = Module.finrank ℤ N.obj)
    (fun V _ ρ hM ↦ ?_) M
  let L : GaloisLatticeCat k := ⟨Rep.of ρ, hM⟩
  let _ : Module.Free ℤ V := instModuleFree k L
  let _ : Module.Finite ℤ V := instModuleFinite k L
  let _ := instIsSaturatedFixedSubrepresentation L
  have hadd := L.finrank_eq_add_finrank_quotient (fixedSubrepresentation L)
  rw [fixedSubrepresentation_toSubmodule] at hadd; rw [kRank_def]
  change IsSplit L ↔
    @Module.finrank ℤ ρ.invariants _ _ (AddCommGroup.toIntModule ρ.invariants) = Module.finrank ℤ V
  rw [finrank_int_congr' _ ρ.invariants.module]
  refine ⟨fun h ↦ ?_, fun h ↦ (isSplit_iff L).mpr fun σ ↦ LinearMap.ext fun x ↦ ?_⟩
  · have htop : ρ.invariants = ⊤ := by
      ext x; simp only [Submodule.mem_top, iff_true]
      exact (ρ.mem_invariants x).mpr fun σ ↦ ρ_apply_of_isSplit L σ x
    rw [htop, finrank_top]
  · let Q := L.quotient (fixedSubrepresentation L)
    let _ : Module.Free ℤ Q.obj := instModuleFree k Q
    change Module.finrank ℤ V = Module.finrank ℤ ρ.invariants +
      @Module.finrank ℤ (V ⧸ ρ.invariants) _ _ (AddCommGroup.toIntModule _) at hadd
    have hq_eq : @Module.finrank ℤ (V ⧸ ρ.invariants) _ _ (AddCommGroup.toIntModule _) =
        @Module.finrank ℤ Q.obj _ _ Q.obj.hV2 := finrank_int_congr' _ Q.obj.hV2
    have hq0 : @Module.finrank ℤ Q.obj _ _ Q.obj.hV2 = 0 := by omega
    have hsub := (@Module.finrank_zero_iff ℤ Q.obj _ _ Q.obj.hV2 _ _).mp hq0
    exact (ρ.mem_invariants x).mp ((Submodule.Quotient.mk_eq_zero _).mp
      (hsub.elim (Submodule.Quotient.mk x : Q.obj) (0 : Q.obj))) σ

/-- The annihilator `((M^∨)^{Γ_k})^\perp ⊆ M` of the `Γ_k`-fixed dual sublattice `(M^∨)^{Γ_k}`,
defining a saturated `Γ_k`-subrepresentation whose quotient is the maximal split quotient of `M`. -/
noncomputable def dualFixedAnnihilator (M : GaloisLatticeCat k) :
    Subrepresentation M.obj.ρ where
  toSubmodule :=
    { carrier := {x : M.obj | ∀ f ∈ M.dual.obj.ρ.invariants, f x = 0}
      add_mem' {x y} hx hy f hf := by rw [map_add, hx f hf, hy f hf, add_zero]
      zero_mem' f _ := map_zero f
      smul_mem' n x hx f hf := by rw [hsmul_int_eq, map_zsmul, hx f hf, smul_zero] }
  apply_mem_toSubmodule σ {x} hx f hf := by
    have hfσ := (M.dual.obj.ρ.mem_invariants f).mp hf σ
    have heval : (M.dual.obj.ρ σ f) (M.obj.ρ σ x) = f x := by
      change f (M.obj.ρ σ⁻¹ (M.obj.ρ σ x)) = f x
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [← hfσ]; exact heval.trans (hx f hf)

/-- Membership in `dualFixedAnnihilator M` is vanishing under every `Γ_k`-fixed dual functional. -/
@[simp, grind =]
theorem mem_dualFixedAnnihilator_iff (M : GaloisLatticeCat k) (x : M.obj) :
    x ∈ dualFixedAnnihilator M ↔ ∀ f ∈ M.dual.obj.ρ.invariants, f x = 0 :=
  Iff.rfl

/-- `dualFixedAnnihilator M` is saturated in `M`. -/
instance instIsSaturatedDualFixedAnnihilator (M : GaloisLatticeCat k) :
    (dualFixedAnnihilator M).IsSaturated := by
  rw [Subrepresentation.isSaturated_iff_smul_mem]; intro n hn x hnx
  rw [mem_dualFixedAnnihilator_iff] at hnx ⊢
  intro f hf; have h0 := hnx f hf
  rw [hsmul_int_eq, map_zsmul, zsmul_eq_mul] at h0
  exact (mul_eq_zero.mp h0).resolve_left hn

/-- The maximal split quotient lattice `M / ((M^∨)^{Γ_k})^\perp`, corresponding contravariantly to
the maximal `k`-split subtorus `T_s ⊆ T`. -/
noncomputable abbrev maximalSplitQuotient (M : GaloisLatticeCat k) : GaloisLatticeCat k :=
  M.quotient (dualFixedAnnihilator M)

/-- `maximalSplitQuotient M` carries the trivial `Γ_k`-action. -/
instance instIsSplitMaximalSplitQuotient (M : GaloisLatticeCat k) :
    IsSplit (maximalSplitQuotient M) := by
  rw [isSplit_iff]; intro σ; apply DFunLike.ext
  intro (q : M.obj ⧸ (dualFixedAnnihilator M).toSubmodule)
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  change Submodule.Quotient.mk (M.obj.ρ σ x) = Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq, Subrepresentation.mem_toSubmodule, mem_dualFixedAnnihilator_iff]
  intro f hf
  have hfσ := (M.dual.obj.ρ.mem_invariants f).mp hf σ
  have heval : (M.dual.obj.ρ σ f) (M.obj.ρ σ x) = f x := by
    change f (M.obj.ρ σ⁻¹ (M.obj.ρ σ x)) = f x
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [map_sub, sub_eq_zero, ← hfσ]; exact heval.trans (congrFun (congrArg DFunLike.coe hfσ.symm) x)

/-- The maximal anisotropic quotient lattice `M / M^{Γ_k}`, corresponding contravariantly to the
maximal `k`-anisotropic subtorus `T_a ⊆ T`. -/
noncomputable abbrev maximalAnisotropicQuotient (M : GaloisLatticeCat k) : GaloisLatticeCat k :=
  M.quotient (fixedSubrepresentation M)

end TauCeti.GaloisLatticeCat

namespace TauCeti.TorusCommHopfAlgCat

open TauCeti

universe u
variable {k : Type u} [Field k]

/-- The geometric rank `rk(T) = rk_ℤ(X^*(T))` of an algebraic `k`-torus `T`. -/
noncomputable def rank (T : TorusCommHopfAlgCat k) : ℕ :=
  Module.finrank ℤ ((characterLatticeFunctor (k := k)).obj T).obj

/-- Unfolded definition of `TorusCommHopfAlgCat.rank`. -/
theorem rank_def (T : TorusCommHopfAlgCat k) :
    rank T = Module.finrank ℤ ((characterLatticeFunctor (k := k)).obj T).obj := by rw [rank]

/-- The **`k`-rank** `rk_k(T) = rk_ℤ(X^*(T)^{Γ_k})` of an algebraic `k`-torus `T`. -/
noncomputable def kRank (T : TorusCommHopfAlgCat k) : ℕ :=
  GaloisLatticeCat.kRank ((characterLatticeFunctor (k := k)).obj T)

/-- Unfolded definition of `TorusCommHopfAlgCat.kRank`. -/
theorem kRank_def (T : TorusCommHopfAlgCat k) :
    kRank T = GaloisLatticeCat.kRank ((characterLatticeFunctor (k := k)).obj T) := by rw [kRank]

/-- An algebraic `k`-torus `T` is **`k`-anisotropic** when `rk_k(T) = 0` (`X^*(T)^{Γ_k} = 0`). -/
def IsAnisotropic (T : TorusCommHopfAlgCat k) : Prop :=
  GaloisLatticeCat.IsAnisotropic ((characterLatticeFunctor (k := k)).obj T)

/-- Unfolded definition of `TorusCommHopfAlgCat.IsAnisotropic`. -/
theorem isAnisotropic_def (T : TorusCommHopfAlgCat k) :
    IsAnisotropic T ↔ GaloisLatticeCat.IsAnisotropic ((characterLatticeFunctor (k := k)).obj T) :=
  Iff.rfl

/-- `T` is `k`-anisotropic if and only if `kRank T = 0`. -/
@[simp, grind =]
theorem isAnisotropic_iff_kRank_eq_zero (T : TorusCommHopfAlgCat k) :
    IsAnisotropic T ↔ kRank T = 0 := GaloisLatticeCat.isAnisotropic_iff_kRank_eq_zero _

/-- `kRank T ≤ rank T` for every algebraic `k`-torus `T`. -/
theorem kRank_le_rank (T : TorusCommHopfAlgCat k) : kRank T ≤ rank T :=
  GaloisLatticeCat.kRank_le_finrank _

end TauCeti.TorusCommHopfAlgCat

/-! ### 2. Separable-Closure Splitting and Arbitrary-Field Torus Equivalence -/

namespace HopfAlgebra

section SeparableDuality

open TauCeti

universe u
variable {k : Type u} [Field k]

private theorem isGroupLikeElem_of_one_tmul {L K A : Type*} [Field L] [Field K] [Algebra L K]
    [CommRing A] [Bialgebra L A] {a : A} (ha : IsGroupLikeElem K (1 ⊗ₜ[L] a : K ⊗[L] A)) :
    IsGroupLikeElem L a := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L K)
    (LinearMap.ker_eq_bot.mpr (algebraMap L K).injective)
  have hπ1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  have hinj_AA : Function.Injective (fun m : A ⊗[L] A ↦ (1 : K) ⊗ₜ[L] m) := fun m₁ m₂ hm ↦ by
    have h := congrArg (TensorProduct.lid L (A ⊗[L] A)).toLinearMap
      (congrArg (LinearMap.rTensor (A ⊗[L] A) π) hm)
    simpa [hπ1] using h
  refine ⟨(algebraMap L K).injective (by
    simpa [Algebra.algebraMap_eq_smul_one] using ha.counit_eq_one),
    hinj_AA ((TensorProduct.AlgebraTensorModule.distribBaseChange L K A A).injective ?_)⟩
  have hcom := ha.comul_eq_tmul_self
  rwa [TauCeti.Coalgebra.baseChange_comul_tmul,
    ← TensorProduct.AlgebraTensorModule.distribBaseChange_tmul] at hcom

private theorem span_groupLike_of_purelyInseparable_split
    {L K A G : Type u} [Field L] [Field K] [Algebra L K] [IsPurelyInseparable L K]
    [CommRing A] [Bialgebra L A] [CommGroup G] (φ : K ⊗[L] A ≃ₐc[K] MonoidAlgebra K G) :
    Submodule.span L (Set.range (_root_.GroupLike.val (R := L) (A := A))) = ⊤ := by
  let R := K ⊗[L] K
  let _ : ConnectedSpace (PrimeSpectrum R) :=
    (IsHomeomorph.homeomorph _ (PrimeSpectrum.isHomeomorph_comap_of_isPurelyInseparable
      (k := L) (K := K) (R := K))).connectedSpace_iff.mpr inferInstance
  let fφ : R ⊗[K] (K ⊗[L] A) →ₐc[R] R ⊗[K] MonoidAlgebra K G :=
    Bialgebra.TensorProduct.map (BialgHom.id R R) φ.toBialgHom
  have hfφ : Function.Bijective fφ := by
    have hmap : Algebra.TensorProduct.map (AlgHom.id K R) φ.toAlgEquiv.toAlgHom =
        fφ.toAlgHom.restrictScalars K := by apply Algebra.TensorProduct.ext'; intro r x; simp [fφ]
    rw [← BialgHom.coe_toAlgHom fφ, ← AlgHom.coe_restrictScalars' K, ← hmap]
    exact Algebra.TensorProduct.map_bijective Function.bijective_id φ.bijective
  let ψ : R ⊗[L] A ≃ₐc[R] MonoidAlgebra R G :=
    (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv L K A R).symm.trans
      ((BialgEquiv.ofBijective fφ hfφ).trans (MonoidAlgebra.scalarTensorBialgEquiv K R (G := G)))
  let μ : R →ₐ[K] K :=
    { toRingHom := (Algebra.TensorProduct.lmul' L : R →ₐ[L] K).toRingHom
      commutes' := fun c ↦ by change Algebra.TensorProduct.lmul' L (c ⊗ₜ[L] (1 : K)) = c; simp }
  have hμ_ψ (w : R ⊗[L] A) :
      MonoidAlgebra.mapRingHom G μ.toRingHom (ψ w) =
        φ (Algebra.TensorProduct.map (μ.restrictScalars L) (AlgHom.id L A) w) := by
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
    | tmul r a =>
      have h1 : ψ ((1 : R) ⊗ₜ[L] a) =
          MonoidAlgebra.mapRingHom G (algebraMap K R) (φ (1 ⊗ₜ[L] a)) := by
        have h0 : ψ ((1 : R) ⊗ₜ[L] a) =
            MonoidAlgebra.scalarTensorBialgEquiv K R ((1 : R) ⊗ₜ[K] φ (1 ⊗ₜ[L] a)) := by
          change (MonoidAlgebra.scalarTensorBialgEquiv K R)
              ((BialgEquiv.ofBijective fφ hfφ)
                ((TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv L K A R).symm
                  ((1 : R) ⊗ₜ[L] a))) = _
          rw [TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv_symm_tmul L K A R
              (1 : R) a, BialgEquiv.ofBijective_apply]
          simp [fφ]
        rw [h0]; ext g; simp
      have hsmul_r (z : MonoidAlgebra K G) :
          MonoidAlgebra.mapRingHom G μ.toRingHom
            (r • MonoidAlgebra.mapRingHom G (algebraMap K R) z) = μ r • z := by
        ext g; simp [Algebra.smul_def]
      have hr : r ⊗ₜ[L] a = r • ((1 : R) ⊗ₜ[L] a) := by simp [TensorProduct.smul_tmul']
      have hμr : Algebra.TensorProduct.map (μ.restrictScalars L) (AlgHom.id L A) (r ⊗ₜ[L] a) =
          μ r • ((1 : K) ⊗ₜ[L] a) := by simp [TensorProduct.smul_tmul']
      rw [hr, map_smul, h1, hsmul_r, ← hr, hμr, map_smul]
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L K)
    (LinearMap.ker_eq_bot.mpr (algebraMap L K).injective)
  have hπ1 : π 1 = 1 := by simpa using LinearMap.congr_fun hπ 1
  let pR : R →ₗ[L] K := (TensorProduct.lid L K).toLinearMap ∘ₗ LinearMap.rTensor K π
  let qA : K ⊗[L] A →ₗ[L] A := (TensorProduct.lid L A).toLinearMap ∘ₗ LinearMap.rTensor A π
  have hg_desc (g : _root_.GroupLike K (K ⊗[L] A)) :
      ∃ g₀ : _root_.GroupLike L A, (1 : K) ⊗ₜ[L] g₀.val = g.val := by
    let g₁ := groupLikeScalarTowerHom (k := L) (L := K) (K := R) (A := A) g
    let σ_swap : R ≃ₐ[L] R := Algebra.TensorProduct.comm L K K
    let g₂ : _root_.GroupLike R (R ⊗[L] A) := σ_swap • g₁
    obtain ⟨m₁, hm₁, -⟩ := (MonoidAlgebra.isGroupLikeElem_iff_eq_single (ψ g₁.val)).mp
      (by rw [← BialgEquiv.val_mapGroupLike]; exact (ψ.mapGroupLike g₁).isGroupLikeElem_val)
    obtain ⟨m₂, hm₂, -⟩ := (MonoidAlgebra.isGroupLikeElem_iff_eq_single (ψ g₂.val)).mp
      (by rw [← BialgEquiv.val_mapGroupLike]; exact (ψ.mapGroupLike g₂).isGroupLikeElem_val)
    have hμ₁ : Algebra.TensorProduct.map (μ.restrictScalars L) (AlgHom.id L A) g₁.val = g.val := by
      rw [val_groupLikeScalarTowerHom]
      induction g.val using TensorProduct.inductionOn with
      | add u v hu hv => simp [hu, hv]
      | tmul c a =>
        change Algebra.TensorProduct.lmul' L (c ⊗ₜ[L] (1 : K)) ⊗ₜ[L] a = c ⊗ₜ[L] a; simp
    have hμ₂ : Algebra.TensorProduct.map (μ.restrictScalars L) (AlgHom.id L A) g₂.val = g.val := by
      change Algebra.TensorProduct.map (μ.restrictScalars L) (AlgHom.id L A)
        (σ_swap • g₁.val) = g.val
      rw [val_groupLikeScalarTowerHom]
      induction g.val using TensorProduct.inductionOn with
      | add u v hu hv => simp [smul_add, hu, hv]
      | tmul c a =>
        change Algebra.TensorProduct.lmul' L
          ((Algebra.TensorProduct.comm L K K) (c ⊗ₜ[L] (1 : K))) ⊗ₜ[L] a = c ⊗ₜ[L] a
        rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.lmul'_apply_tmul, one_mul]
    have hm12 : m₁ = m₂ := by
      have h1 := hμ_ψ g₁.val; rw [hm₁, hμ₁] at h1
      have h2 := hμ_ψ g₂.val; rw [hm₂, hμ₂] at h2
      simp only [MonoidAlgebra.mapRingHom_single, map_one] at h1 h2
      exact MonoidAlgebra.single_left_injective (R := K) one_ne_zero (h1.trans h2.symm)
    have hg12 : g₁.val = g₂.val := ψ.injective (hm₁.trans (hm12 ▸ hm₂.symm))
    have hleft : LinearMap.rTensor A pR g₁.val = (1 : K) ⊗ₜ[L] qA g.val := by
      rw [val_groupLikeScalarTowerHom]
      induction g.val using TensorProduct.inductionOn with
      | add u v hu hv => simp [TensorProduct.tmul_add, hu, hv]
      | tmul c a =>
        change (TensorProduct.lid L K) (LinearMap.rTensor K π (c ⊗ₜ[L] (1 : K))) ⊗ₜ[L] a =
          (1 : K) ⊗ₜ[L] ((TensorProduct.lid L A) (LinearMap.rTensor A π (c ⊗ₜ[L] a)))
        simp [TensorProduct.smul_tmul]
    have hright : LinearMap.rTensor A pR g₂.val = g.val := by
      change LinearMap.rTensor A pR (σ_swap • g₁.val) = g.val
      rw [val_groupLikeScalarTowerHom]
      induction g.val using TensorProduct.inductionOn with
      | add u v hu hv => simp [smul_add, hu, hv]
      | tmul c a =>
        change (TensorProduct.lid L K) (LinearMap.rTensor K π ((1 : K) ⊗ₜ[L] c)) ⊗ₜ[L] a =
          c ⊗ₜ[L] a
        simp [hπ1]
    have heq : (1 : K) ⊗ₜ[L] qA g.val = g.val := hleft.symm.trans ((congrArg _ hg12).trans hright)
    exact ⟨⟨qA g.val, isGroupLikeElem_of_one_tmul (heq.symm ▸ g.isGroupLikeElem_val)⟩, heq⟩
  rw [eq_top_iff]; intro a _
  have hspanK : Submodule.span K
      (Set.range (_root_.GroupLike.val (R := K) (A := K ⊗[L] A))) = ⊤ := by
    rw [← Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top]
    exact CoalgHom.groupLikeSetSpan_eq_top_of_surjective φ.symm.toCoalgHom φ.symm.surjective
      (TauCeti.MonoidAlgebra.groupLikeSetSpan_eq_top K G)
  rw [← (by simp [qA, hπ1] : qA ((1 : K) ⊗ₜ[L] a) = a)]
  suffices ∀ z ∈ Submodule.span K (Set.range (_root_.GroupLike.val (R := K) (A := K ⊗[L] A))),
      ∀ d : K, qA (d • z) ∈ Submodule.span L (Set.range (_root_.GroupLike.val (R := L) (A := A)))
    by simpa using this ((1 : K) ⊗ₜ[L] a) (by rw [hspanK]; trivial) 1
  intro z hz
  refine Submodule.span_induction (fun y hy d ↦ ?_) (fun d ↦ by simp)
    (fun u v _ _ hu hv d ↦ by rw [smul_add, map_add]; exact add_mem (hu d) (hv d))
    (fun e u _ hu d ↦ by rw [smul_smul]; exact hu (d * e)) hz
  obtain ⟨g, rfl⟩ := hy; obtain ⟨g₀, hg₀⟩ := hg_desc g
  rw [← hg₀, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [qA, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul]
  exact Submodule.smul_mem _ (π d) (Submodule.subset_span ⟨g₀, rfl⟩)

/-- **Splitting of multiplicative-type groups over `SeparableClosure k`**: for any field `k`
(including imperfect fields), the base change to `SeparableClosure k` of any finite-type
multiplicative-type coordinate Hopf algebra `H` is spanned by its group-like elements. -/
theorem groupLikeSpanned_baseChange_separableClosure
    {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : multiplicativeTypeCommHopfAlgProperty k H) :
    DiagonalizableGroup.groupLikeSpannedProperty (SeparableClosure k)
      (FiniteTypeCommHopfAlgCat.baseChange (K := SeparableClosure k) H) := by
  rw [DiagonalizableGroup.groupLikeSpannedProperty_iff,
    Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top]
  obtain ⟨G, ⟨iG⟩⟩ :=
    (multiplicativeTypeCommHopfAlgProperty_iff_exists_iso_coordinateRing k H).mp hH
  let eG : MonoidAlgebra (AlgebraicClosure k) G ≃ₐc[AlgebraicClosure k]
      AlgebraicClosure k ⊗[k] H.obj :=
    _root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso iG)
  exact span_groupLike_of_purelyInseparable_split
    (eG.trans (TauCeti.Bialgebra.TensorProduct.baseChangeTowerBialgEquiv k
      (SeparableClosure k) H.obj (AlgebraicClosure k)).symm).symm

/-- **Unique Galois descent of geometric character maps over arbitrary fields**: for any two
finite-type `k`-group schemes of multiplicative type `H` and `K`, every `Γ_k`-equivariant
homomorphism `geometricCharacterGroup H.obj →* geometricCharacterGroup K.obj` is induced by a
unique `k`-Hopf morphism `H.obj ⟶ K.obj`. -/
theorem existsUnique_geometricCharacterMap_eq_of_multiplicativeType
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : multiplicativeTypeCommHopfAlgProperty k H)
    (hK : multiplicativeTypeCommHopfAlgProperty k K)
    (f : CommHopfAlgCat.geometricCharacterGroup H.obj →*
      CommHopfAlgCat.geometricCharacterGroup K.obj)
    (hf : ∀ (σ : Field.absoluteGaloisGroup k) x, f (σ • x) = σ • f x) :
    ∃! g : H.obj ⟶ K.obj, CommHopfAlgCat.geometricCharacterMap g = f := by
  let L := SeparableClosure k; let E := AlgebraicClosure k
  let HL := CommHopfAlgCat.baseChange (K := L) H.obj
  let KL := CommHopfAlgCat.baseChange (K := L) K.obj
  have hspanH : Submodule.span L (Set.range (_root_.GroupLike.val (R := L) (A := HL))) = ⊤ :=
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top (R := L) (C := HL)).mp
      ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
        (groupLikeSpanned_baseChange_separableClosure hH))
  have hspanK : Submodule.span L (Set.range (_root_.GroupLike.val (R := L) (A := KL))) = ⊤ :=
    (Subcoalgebra.groupLikeSetSpan_eq_top_iff_span_eq_top (R := L) (C := KL)).mp
      ((DiagonalizableGroup.groupLikeSpannedProperty_iff _ _).mp
        (groupLikeSpanned_baseChange_separableClosure hK))
  let eH := groupLikeScalarTowerEquiv (k := k) (L := L) (K := E) (A := H.obj) hspanH
  let eK := groupLikeScalarTowerEquiv (k := k) (L := L) (K := E) (A := K.obj) hspanK
  let fL : _root_.GroupLike L HL →* _root_.GroupLike L KL :=
    { toFun := fun x ↦ eK.symm (f (eH x)), map_one' := by simp, map_mul' := by simp }
  have hlinH := linearIndep_groupLikeVal (R := L) (A := HL)
  let FL : HL →ₐc[L] KL := fL.liftBialgHom hlinH hspanH
  have hfL_smul (τ : L ≃ₐ[k] L) (x : _root_.GroupLike L HL) : fL (τ • x) = τ • fL x := by
    let σ : Field.absoluteGaloisGroup k := (absoluteGaloisGroupRestrictEquiv k).symm τ
    have hστ (a : L) : (Field.absoluteGaloisGroup.toAlgEquiv σ) (algebraMap L E a) =
        algebraMap L E (τ a) := absoluteGaloisGroupRestrictEquiv_symm_apply_coe k τ a
    apply eK.injective
    have h1 : eH (τ • x) = σ • eH x := by
      apply _root_.GroupLike.val_injective; rw [CommHopfAlgCat.val_smul]
      exact congrArg _root_.GroupLike.val
        (groupLikeScalarTowerEquiv_smul hspanH (Field.absoluteGaloisGroup.toAlgEquiv σ) τ hστ x)
    have h2 : eK (τ • fL x) = σ • eK (fL x) := by
      apply _root_.GroupLike.val_injective; rw [CommHopfAlgCat.val_smul]
      exact congrArg _root_.GroupLike.val
        (groupLikeScalarTowerEquiv_smul hspanK (Field.absoluteGaloisGroup.toAlgEquiv σ) τ hστ
          (fL x))
    change eK (eK.symm (f (eH (τ • x)))) = eK (τ • fL x)
    rw [eK.apply_symm_apply, h1, hf σ, h2]
    exact congrArg (σ • ·) (eK.apply_symm_apply (f (eH x))).symm
  have hequiv (τ : L ≃ₐ[k] L) (x : L ⊗[k] H.obj) :
      FL (TensorProduct.map τ.toLinearMap LinearMap.id x) =
        TensorProduct.map τ.toLinearMap LinearMap.id (FL x) := by
    apply (FL.map_smul_iff_groupLike hspanH τ).2 _ x
    simp only [FL, MonoidHom.mapGroupLike_liftBialgHom]; exact hfL_smul τ
  let g : H.obj ⟶ K.obj := _root_.CommHopfAlgCat.ofHom (FL.galoisDescend hequiv)
  have hg : CommHopfAlgCat.geometricCharacterMap g = f := by
    apply MonoidHom.ext; intro x; obtain ⟨x₀, rfl⟩ := eH.surjective x
    apply _root_.GroupLike.val_injective
    rw [CommHopfAlgCat.val_geometricCharacterMap, CommHopfAlgCat.hom_baseChangeMap]
    simp only [g, _root_.CommHopfAlgCat.hom_ofHom]
    have hnat (z : L ⊗[k] H.obj) :
        Bialgebra.TensorProduct.map (BialgHom.id E E) (FL.galoisDescend hequiv)
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L E) (AlgHom.id k H.obj) z) =
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L E) (AlgHom.id k K.obj)
            (FL z) := by
      induction z using TensorProduct.inductionOn with
      | add u v hu hv => simp only [map_add, hu, hv]
      | tmul c h =>
        have hch : FL (c ⊗ₜ[k] h) = c ⊗ₜ[k] (FL.galoisDescend hequiv) h :=
          (DFunLike.congr_fun (FL.map_galoisDescend hequiv).symm (c ⊗ₜ[k] h)).trans
            (by rw [Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply])
        refine (by simp : _ = (algebraMap L E) c ⊗ₜ[k] (FL.galoisDescend hequiv) h).trans ?_
        refine (by simp :
          Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L E) (AlgHom.id k K.obj)
            (c ⊗ₜ[k] (FL.galoisDescend hequiv) h) =
            (algebraMap L E) c ⊗ₜ[k] (FL.galoisDescend hequiv) h).symm.trans ?_
        exact congrArg
          (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k L E) (AlgHom.id k K.obj)) hch.symm
    change (Bialgebra.TensorProduct.map (BialgHom.id E E) (FL.galoisDescend hequiv))
        (eH x₀).val = (f (eH x₀)).val
    rw [val_groupLikeScalarTowerEquiv (K := E) hspanH x₀, hnat x₀.val,
      fL.liftBialgHom_apply_val hlinH hspanH x₀,
      ← val_groupLikeScalarTowerEquiv (K := E) hspanK (fL x₀)]
    exact congrArg _root_.GroupLike.val (eK.apply_symm_apply (f (eH x₀)))
  exact ⟨g, hg, fun g' hg' ↦ hH.geometricCharacterMap_injective (hg'.trans hg.symm)⟩

/-- Surjectivity of `CommHopfAlgCat.geometricCharacterRepresentationMap` between finite-type
`k`-groups of multiplicative type over an arbitrary field `k`. -/
theorem geometricCharacterRepresentationMap_surjective_of_multiplicativeType
    {H K : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : multiplicativeTypeCommHopfAlgProperty k H)
    (hK : multiplicativeTypeCommHopfAlgProperty k K) :
    Function.Surjective
      (CommHopfAlgCat.geometricCharacterRepresentationMap (H := H.obj) (K := K.obj)) := by
  intro f
  dsimp only [CommHopfAlgCat.geometricCharacterRepresentation, Rep.ofMulDistribMulAction] at f
  let q : CommHopfAlgCat.geometricCharacterGroup H.obj →*
      CommHopfAlgCat.geometricCharacterGroup K.obj :=
    f.hom.toLinearMap.toAddMonoidHom.toMultiplicative
  have hq (σ : Field.absoluteGaloisGroup k) x : q (σ • x) = σ • q x :=
    congrArg (Additive.toMul (α := CommHopfAlgCat.geometricCharacterGroup K.obj))
      (Representation.IntertwiningMap.isIntertwining _ _ f.hom σ (Additive.ofMul x))
  obtain ⟨g, hg, -⟩ := existsUnique_geometricCharacterMap_eq_of_multiplicativeType hH hK q hq
  refine ⟨g, ?_⟩
  apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x
  simp only [Representation.IntertwiningMap.toLinearMap_apply]
  apply (Additive.toMul (α := CommHopfAlgCat.geometricCharacterGroup K.obj)).injective
  exact (congrArg Additive.toMul
    (CommHopfAlgCat.geometricCharacterRepresentationMap_hom_apply g x)).trans
    ((CommHopfAlgCat.toMul_additiveCharacterMap g x).trans (DFunLike.congr_fun hg x.toMul))

/-- Fullness of `TorusCommHopfAlgCat.characterLatticeFunctor` over an arbitrary field `k`. -/
theorem torusCharacterLatticeFunctor_full :
    (TorusCommHopfAlgCat.characterLatticeFunctor (k := k)).Full where
  map_surjective {S T} f := by
    let q := eqToHom (TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj S).symm ≫ f.hom ≫
      eqToHom (TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj T)
    obtain ⟨g, hg⟩ := geometricCharacterRepresentationMap_surjective_of_multiplicativeType
      (S.property.multiplicativeType k S.obj) (T.property.multiplicativeType k T.obj) q
    refine ⟨ObjectProperty.homMk (ObjectProperty.homMk g), ?_⟩
    apply ObjectProperty.hom_ext
    simp only [TorusCommHopfAlgCat.characterLatticeFunctor_map_hom, ObjectProperty.homMk_hom, hg, q]
    simp

/-- **Arbitrary-field equivalence between tori and Galois lattices**: over any field `k`,
`TorusCommHopfAlgCat.characterLatticeFunctor` is an equivalence of categories. -/
theorem torusCharacterLatticeFunctor_isEquivalence :
    (TorusCommHopfAlgCat.characterLatticeFunctor (k := k)).IsEquivalence := by
  let _ := torusCharacterLatticeFunctor_full (k := k)
  exact {}

/-- **Arbitrary-field equivalence between tori and cocharacter Galois lattices**: over any field
`k`, `TorusCommHopfAlgCat.cocharacterLatticeFunctor` is an equivalence of categories. -/
theorem torusCocharacterLatticeFunctor_isEquivalence :
    (TorusCommHopfAlgCat.cocharacterLatticeFunctor (k := k)).IsEquivalence := by
  let _ := torusCharacterLatticeFunctor_isEquivalence (k := k)
  exact Functor.isEquivalence_of_iso
    (TorusCommHopfAlgCat.cocharacterLatticeFunctorIsoDual (k := k)).symm

end SeparableDuality

end HopfAlgebra
