module

public import PaperLib.RepresentationTheory.ReductiveGroup.AlgebraicTori
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Torus
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.NormTorus.Complex
public import TauCeti.FieldTheory.Galois.Complex

import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.GeometricCharacter
import TauCeti.Algebra.AlgebraicGroup.MultiplicativeType.Isogeny
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.CharacterLattice
import TauCeti.Algebra.Bialgebra.MonoidAlgebra.Product
import TauCeti.LinearAlgebra.FreeModule.PID

/-!
# Reynolds Lattice Averaging and the Split--Anisotropic Torus Isogeny

Integral Reynolds group-norm averaging on Galois lattices, invariance of `k`-rank under
contragredient duality, maximal split and anisotropic subtori of algebraic `k`-tori, the central
multiplication isogeny `T_s × T_a → T`, and concrete split and real circle torus witnesses under
standard Lean axioms.

## Main declarations

- `TauCeti.GaloisLatticeCat.reynoldsNorm`,
  `TauCeti.GaloisLatticeCat.ker_reynoldsNorm_eq_dualFixedAnnihilator`,
  `TauCeti.GaloisLatticeCat.kRank_dual`,
  `TauCeti.GaloisLatticeCat.instIsAnisotropicMaximalAnisotropicQuotient`,
  `TauCeti.GaloisLatticeCat.splitAnisotropicHom`,
  `TauCeti.GaloisLatticeCat.splitAnisotropicHom_injective_and_finite_quotient`: Reynolds norm
  kernel, dual `k`-rank identity, anisotropy of `M / M^{Γ_k}`, and finite-cokernel embedding
  `M ⟶ M_s ⊕ M_a`.
- `TauCeti.TorusCommHopfAlgCat.prod`, `TauCeti.TorusCommHopfAlgCat.characterLatticeProdIso`,
  `TauCeti.TorusCommHopfAlgCat.maximalSplitSubtorus`,
  `TauCeti.TorusCommHopfAlgCat.maximalAnisotropicSubtorus`,
  `TauCeti.TorusCommHopfAlgCat.rank_eq_kRank_add_rank_maximalAnisotropicSubtorus`,
  `TauCeti.TorusCommHopfAlgCat.splitAnisotropicIsogeny`,
  `TauCeti.TorusCommHopfAlgCat.isCentralIsogeny_splitAnisotropicIsogeny`: torus products, maximal
  split and anisotropic subtori, rank additivity, and central isogeny `T_s × T_a → T`.
- `HopfAlgebra.splitTorus`, `HopfAlgebra.rank_and_kRank_splitTorus`,
  `HopfAlgebra.realCircleSignRep`, `HopfAlgebra.realCircleTorus`,
  `HopfAlgebra.rank_and_anisotropic_realCircleTorus`: split torus `𝔾_{m,k}^n` and real norm-one
  circle torus `R^{(1)}_{ℂ/ℝ} 𝔾_m` witnesses.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

section RepProdHelpers

universe uR uG uV
variable {R : Type uR} [CommRing R] {G : Type uG} [Group G]

private noncomputable def repProdLift {M A B : Rep.{uV} R G} (f : M ⟶ A) (g : M ⟶ B) :
    M ⟶ A.prod B :=
  Rep.ofHom
    { toLinearMap := LinearMap.prod f.hom.toLinearMap g.hom.toLinearMap
      isIntertwining' := fun σ ↦ LinearMap.ext fun x ↦ Prod.ext
        (LinearMap.congr_fun (f.hom.isIntertwining' σ) x)
        (LinearMap.congr_fun (g.hom.isIntertwining' σ) x) }

private noncomputable def repQuotientMk (A : Rep.{uV} R G) (S : Subrepresentation A.ρ) :
    A ⟶ Rep.quotientOfSubrepresentation S :=
  Rep.ofHom ⟨S.toSubmodule.mkQ, fun _ ↦ rfl⟩

private noncomputable def repIsoOfBijective {A B : Rep.{uV} R G} (f : A ⟶ B)
    (hf : Function.Bijective f.hom) : A ≅ B :=
  Rep.mkIso <| Representation.Equiv.mk
    (LinearEquiv.ofBijective f.hom.toLinearMap hf)
    f.hom.isIntertwining'

private noncomputable def repProdCongr {A₁ A₂ B₁ B₂ : Rep.{uV} R G}
    (e₁ : A₁ ≅ A₂) (e₂ : B₁ ≅ B₂) : A₁.prod B₁ ≅ A₂.prod B₂ :=
  let f₁ := Representation.equivOfIso e₁
  let f₂ := Representation.equivOfIso e₂
  Rep.mkIso <| Representation.Equiv.mk
    (LinearEquiv.prodCongr f₁.toLinearEquiv f₂.toLinearEquiv)
    fun σ ↦ LinearMap.ext fun p ↦ Prod.ext
      (Representation.IntertwiningMap.isIntertwining _ _ f₁.toIntertwiningMap σ p.1)
      (Representation.IntertwiningMap.isIntertwining _ _ f₂.toIntertwiningMap σ p.2)

private theorem repBijective_of_surjective_of_finrank_eq
    [IsDomain R] [IsPrincipalIdealRing R] {A B : Rep.{uV} R G}
    [Module.Free R A] [Module.Finite R A] [Module.Free R B]
    (f : A ⟶ B) (hsurj : Function.Surjective f.hom)
    (hrk : @Module.finrank R A _ _ A.hV2 = @Module.finrank R B _ _ B.hV2) :
    Function.Bijective f.hom := by
  refine ⟨?_, hsurj⟩
  let φ : A →ₗ[R] B := f.hom.toLinearMap
  have hsurjφ : Function.Surjective φ := hsurj
  let eq_quot : (A ⧸ LinearMap.ker φ) ≃ₗ[R] B := φ.quotKerEquivOfSurjective hsurjφ
  let _ : Module.Free R (A ⧸ LinearMap.ker φ) := Module.Free.of_equiv eq_quot.symm
  let _ : Module.Free R (LinearMap.ker φ) := (LinearMap.ker φ).free_of_isPrincipalIdealRing
  have hsum := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  have hq : Module.finrank R (A ⧸ LinearMap.ker φ) = @Module.finrank R B _ _ B.hV2 :=
    eq_quot.finrank_eq
  have hker0 : Module.finrank R (LinearMap.ker φ) = 0 := by omega
  have hsub : Subsingleton (LinearMap.ker φ) := (Module.finrank_zero_iff (R := R)).mp hker0
  rw [show (f.hom : A → B) = φ from rfl, ← LinearMap.ker_eq_bot]
  exact (Submodule.eq_bot_iff _).mpr fun x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ 0)

end RepProdHelpers

/-! ### 1. Reynolds Group-Norm Averaging and Dual `k`-Rank Identity -/

namespace TauCeti.GaloisLatticeCat

section ReynoldsAndSublattices

open TauCeti

universe u
variable {k : Type u} [Field k]

private theorem finrank_int_congr'' {V : Type*} [AddCommGroup V] (m₁ m₂ : Module ℤ V) :
    @Module.finrank ℤ V _ _ m₁ = @Module.finrank ℤ V _ _ m₂ := by
  obtain rfl : m₁ = m₂ := Subsingleton.elim _ _; rfl

private theorem finite_actionQuotient (M : GaloisLatticeCat k) : Finite (actionQuotient M) :=
  Finite.of_surjective _ (separableActionFieldToActionQuotient_surjective M)

private theorem with_std_module (P : GaloisLatticeCat k → Prop)
    (h : ∀ (V : Type u) [AddCommGroup V] (ρ : Representation ℤ (Field.absoluteGaloisGroup k) V)
      (hM : galoisLatticeProperty k (Rep.of ρ)), P ⟨Rep.of ρ, hM⟩)
    (M : GaloisLatticeCat k) : P M := by
  rcases M with ⟨@⟨V, hV1, hV2, ρ⟩, hM⟩
  obtain rfl : hV2 = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  exact h V ρ hM

/-- The integral Reynolds group-norm endomorphism `S_M = ∑_{g ∈ F} g : M →ₗ[ℤ] M` over the finite
faithful quotient `F = actionQuotient M`. -/
noncomputable def reynoldsNorm (M : GaloisLatticeCat k) : M.obj →ₗ[ℤ] M.obj := by
  let _ : Finite (actionQuotient M) := finite_actionQuotient M
  let _ : Fintype (actionQuotient M) := Fintype.ofFinite (actionQuotient M)
  exact (actionQuotientRepresentation M).norm

private theorem reynoldsNorm_mem_invariants (M : GaloisLatticeCat k) (x : M.obj) :
    reynoldsNorm M x ∈ M.obj.ρ.invariants := by
  let _ : Finite (actionQuotient M) := finite_actionQuotient M
  let _ : Fintype (actionQuotient M) := Fintype.ofFinite (actionQuotient M)
  refine (M.obj.ρ.mem_invariants _).mpr fun σ ↦ ?_
  rw [reynoldsNorm, ← actionQuotientRepresentation_mk_apply M σ]
  exact Representation.self_norm_apply (actionQuotientRepresentation M) (σ : actionQuotient M) x

private theorem reynoldsNorm_ρ_apply (M : GaloisLatticeCat k)
    (σ : Field.absoluteGaloisGroup k) (x : M.obj) :
    reynoldsNorm M (M.obj.ρ σ x) = reynoldsNorm M x := by
  let _ : Finite (actionQuotient M) := finite_actionQuotient M
  let _ : Fintype (actionQuotient M) := Fintype.ofFinite (actionQuotient M)
  rw [reynoldsNorm, ← actionQuotientRepresentation_mk_apply M σ]
  exact Representation.norm_self_apply (actionQuotientRepresentation M) (σ : actionQuotient M) x

private theorem reynoldsNorm_of_mem_invariants (M : GaloisLatticeCat k) {x : M.obj}
    (hx : x ∈ M.obj.ρ.invariants) :
    reynoldsNorm M x = (Nat.card (actionQuotient M) : ℤ) • x := by
  let _ : Finite (actionQuotient M) := finite_actionQuotient M
  let _ : Fintype (actionQuotient M) := Fintype.ofFinite (actionQuotient M)
  have hact (g : actionQuotient M) : actionQuotientRepresentation M g x = x := by
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective M.obj.ρ.ker g
    exact (actionQuotientRepresentation_mk_apply M σ x).trans ((M.obj.ρ.mem_invariants x).mp hx σ)
  simp [reynoldsNorm, Representation.norm, hact, Nat.card_eq_fintype_card]

private theorem actionQuotient_card_ne_zero (M : GaloisLatticeCat k) :
    (Nat.card (actionQuotient M) : ℤ) ≠ 0 := by
  let _ : Finite (actionQuotient M) := finite_actionQuotient M
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp Nat.card_pos)

/-- **Kernel of the Reynolds norm**: `ker(S_M)` coincides identically over `ℤ` with the annihilator
`((M^∨)^{Γ_k})^\perp` (`dualFixedAnnihilator M`). -/
theorem ker_reynoldsNorm_eq_dualFixedAnnihilator (M : GaloisLatticeCat k) :
    LinearMap.ker (reynoldsNorm M) = (dualFixedAnnihilator M).toSubmodule := by
  classical
  refine with_std_module (fun N ↦ LinearMap.ker (reynoldsNorm N) =
    (dualFixedAnnihilator N).toSubmodule) (fun V _ ρ hM ↦ ?_) M
  let L : GaloisLatticeCat k := ⟨Rep.of ρ, hM⟩
  let _ : Module.Free ℤ V := instModuleFree k L
  let _ : Module.Finite ℤ V := instModuleFinite k L
  let _ : Finite (actionQuotient L) := finite_actionQuotient L
  let _ : Fintype (actionQuotient L) := Fintype.ofFinite (actionQuotient L)
  ext x; rw [LinearMap.mem_ker, Subrepresentation.mem_toSubmodule, mem_dualFixedAnnihilator_iff L]
  refine ⟨fun hx f hf ↦ ?_, fun hx ↦ ?_⟩
  · have hfg (g : actionQuotient L) : f (actionQuotientRepresentation L g x) = f x := by
      obtain ⟨σ, rfl⟩ := QuotientGroup.mk'_surjective L.obj.ρ.ker g
      rw [QuotientGroup.mk'_apply, actionQuotientRepresentation_mk_apply]
      change f (ρ σ x) = f x
      have hfσ := (L.dual.obj.ρ.mem_invariants f).mp hf σ
      have hev : (L.dual.obj.ρ σ f) (ρ σ x) = f (ρ σ x) := by rw [hfσ]
      rw [← hev]; change f (ρ σ⁻¹ (ρ σ x)) = f x
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    have hsum : f (reynoldsNorm L x) = (Nat.card (actionQuotient L) : ℤ) * f x := by
      simp only [reynoldsNorm, Representation.norm, LinearMap.coe_sum, Finset.sum_apply, map_sum,
        hfg, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    rw [hx, map_zero] at hsum
    exact (mul_eq_zero.mp hsum.symm).resolve_left (actionQuotient_card_ne_zero L)
  · let b := Module.Free.chooseBasis ℤ V
    refine b.ext_elem fun i ↦ ?_
    rw [map_zero, Finsupp.zero_apply]
    let f : Module.Dual ℤ V := (b.coord i).comp (reynoldsNorm L)
    exact hx f ((L.dual.obj.ρ.mem_invariants f).mpr fun σ ↦ LinearMap.ext fun y ↦ by
      change b.coord i (reynoldsNorm L (ρ σ⁻¹ y)) = b.coord i (reynoldsNorm L y)
      rw [reynoldsNorm_ρ_apply L])

/-- Trivial intersection `M^{Γ_k} ∩ ((M^∨)^{Γ_k})^\perp = 0`. -/
theorem invariants_inf_dualFixedAnnihilator (M : GaloisLatticeCat k) :
    M.obj.ρ.invariants ⊓ (dualFixedAnnihilator M).toSubmodule = ⊥ := by
  refine with_std_module (fun N ↦ N.obj.ρ.invariants ⊓ (dualFixedAnnihilator N).toSubmodule = ⊥)
    (fun V _ ρ hM ↦ ?_) M
  let L : GaloisLatticeCat k := ⟨Rep.of ρ, hM⟩
  let _ : Module.Free ℤ V := instModuleFree k L
  rw [← ker_reynoldsNorm_eq_dualFixedAnnihilator L, Submodule.eq_bot_iff]
  rintro x ⟨hx_inv, hx_ker⟩
  have h0 := reynoldsNorm_of_mem_invariants L hx_inv
  rw [LinearMap.mem_ker.mp hx_ker] at h0
  exact (smul_eq_zero.mp h0.symm).resolve_left (actionQuotient_card_ne_zero L)

/-- Every `|F| • x` decomposes into `M^{Γ_k} ⊔ ((M^∨)^{Γ_k})^\perp`. -/
theorem card_actionQuotient_smul_mem_sup (M : GaloisLatticeCat k) (x : M.obj) :
    (Nat.card (actionQuotient M) : ℤ) • x ∈
      (M.obj.ρ.invariants ⊔ (dualFixedAnnihilator M).toSubmodule : Submodule ℤ M.obj) := by
  refine with_std_module (fun N ↦ ∀ y : N.obj,
    (Nat.card (actionQuotient N) : ℤ) • y ∈
      (N.obj.ρ.invariants ⊔ (dualFixedAnnihilator N).toSubmodule : Submodule ℤ N.obj))
    (fun V _ ρ hM y ↦ ?_) M x
  let L : GaloisLatticeCat k := ⟨Rep.of ρ, hM⟩
  let N := (Nat.card (actionQuotient L) : ℤ)
  rw [(by abel : N • y = reynoldsNorm L y + (N • y - reynoldsNorm L y))]
  refine add_mem (Submodule.mem_sup_left (reynoldsNorm_mem_invariants L y))
    (Submodule.mem_sup_right ?_)
  rw [← ker_reynoldsNorm_eq_dualFixedAnnihilator L, LinearMap.mem_ker, map_sub, map_smul,
    reynoldsNorm_of_mem_invariants L (reynoldsNorm_mem_invariants L y), sub_self]

/-- Full-rank finite-index decomposition: `M^{Γ_k} ⊔ ((M^∨)^{Γ_k})^\perp` has finite index in `M`
and `rk_ℤ(M) = kRank(M) + rk_ℤ(((M^∨)^{Γ_k})^\perp)`. -/
theorem finite_quotient_and_finrank_invariants_sup_dualFixedAnnihilator
    (M : GaloisLatticeCat k) :
    Finite (M.obj ⧸
        (M.obj.ρ.invariants ⊔ (dualFixedAnnihilator M).toSubmodule : Submodule ℤ M.obj)) ∧
      Module.finrank ℤ M.obj =
        kRank M + Module.finrank ℤ (dualFixedAnnihilator M).toSubmodule := by
  refine with_std_module (fun N ↦
    Finite (N.obj ⧸
        (N.obj.ρ.invariants ⊔ (dualFixedAnnihilator N).toSubmodule : Submodule ℤ N.obj)) ∧
      Module.finrank ℤ N.obj =
        kRank N + Module.finrank ℤ (dualFixedAnnihilator N).toSubmodule)
    (fun V _ ρ hM ↦ ?_) M
  let L : GaloisLatticeCat k := ⟨Rep.of ρ, hM⟩
  let _ : Module.Free ℤ V := instModuleFree k L
  let _ : Module.Finite ℤ V := instModuleFinite k L
  let S : Submodule ℤ V := ρ.invariants ⊔ (dualFixedAnnihilator L).toSubmodule
  let _ : Module.Free ℤ S := S.free_of_isPrincipalIdealRing
  let _ : Module.Free ℤ ρ.invariants := ρ.invariants.free_of_isPrincipalIdealRing
  let _ : Module.Free ℤ (dualFixedAnnihilator L).toSubmodule :=
    (dualFixedAnnihilator L).toSubmodule.free_of_isPrincipalIdealRing
  let φ : V →ₗ[ℤ] S :=
    (LinearMap.lsmul ℤ V (Nat.card (actionQuotient L) : ℤ)).codRestrict S
      (card_actionQuotient_smul_mem_sup L)
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    smul_right_injective V (actionQuotient_card_ne_zero L) (congrArg Subtype.val hxy)
  have hrk_S : Module.finrank ℤ S = Module.finrank ℤ V :=
    le_antisymm (Submodule.finrank_le S) (LinearMap.finrank_le_finrank_of_injective hφ_inj)
  have hcoprod_inj : Function.Injective
      (LinearMap.coprod ρ.invariants.subtype (dualFixedAnnihilator L).toSubmodule.subtype) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; rintro ⟨a, b⟩ hab
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, Submodule.coe_subtype, Submodule.coe_subtype,
      add_eq_zero_iff_eq_neg] at hab
    have ha : (a : V) ∈ ρ.invariants ⊓ (dualFixedAnnihilator L).toSubmodule :=
      ⟨a.2, hab ▸ neg_mem b.2⟩
    rw [invariants_inf_dualFixedAnnihilator L] at ha
    have ha0 : (a : V) = 0 := ha
    exact Prod.ext (Subtype.ext ha0)
      (Subtype.ext (by rw [ha0] at hab; exact neg_eq_zero.mp hab.symm))
  let e_sup : (ρ.invariants × (dualFixedAnnihilator L).toSubmodule) ≃ₗ[ℤ] S :=
    (LinearEquiv.ofInjective _ hcoprod_inj).trans
      (LinearEquiv.ofEq _ S ((LinearMap.range_coprod _ _).trans
        (congrArg₂ (· ⊔ ·) (Submodule.range_subtype _) (Submodule.range_subtype _))))
  have hrk_sum : Module.finrank ℤ S =
      kRank L + Module.finrank ℤ (dualFixedAnnihilator L).toSubmodule := by
    rw [← e_sup.finrank_eq, Module.finrank_prod, kRank_def]
  exact ⟨Submodule.finiteQuotientOfFreeOfRankEq S hrk_S, hrk_S.symm.trans hrk_sum⟩

/-- Rank of `maximalSplitQuotient M` equals `kRank M`. -/
theorem finrank_maximalSplitQuotient (M : GaloisLatticeCat k) :
    Module.finrank ℤ (maximalSplitQuotient M).obj = kRank M := by
  have h1 := (finite_quotient_and_finrank_invariants_sup_dualFixedAnnihilator M).2
  have h2 := M.finrank_eq_add_finrank_quotient (dualFixedAnnihilator M)
  change Module.finrank ℤ M.obj =
    Module.finrank ℤ (dualFixedAnnihilator M).toSubmodule +
      Module.finrank ℤ (maximalSplitQuotient M).obj at h2
  omega

/-- **Duality preserves `k`-rank**: `rk_ℤ((M^∨)^{Γ_k}) = rk_ℤ(M^{Γ_k})`. -/
@[simp, grind =]
theorem kRank_dual (M : GaloisLatticeCat k) : kRank M.dual = kRank M := by
  classical
  refine with_std_module (fun N ↦ kRank N.dual = kRank N) (fun V _ ρ hM ↦ ?_) M
  let L : GaloisLatticeCat k := ⟨Rep.of ρ, hM⟩
  let Q := maximalSplitQuotient L
  let _ : Module.Free ℤ Q.obj := instModuleFree k Q
  let _ : Module.Finite ℤ Q.obj := instModuleFinite k Q
  let _ := instIsSplitMaximalSplitQuotient L
  let q := (dualFixedAnnihilator L).toSubmodule.mkQ
  have hpull (g : Module.Dual ℤ Q.obj) : g.comp q ∈ L.dual.obj.ρ.invariants :=
    (L.dual.obj.ρ.mem_invariants _).mpr fun σ ↦ LinearMap.ext fun x ↦ by
      change g (q (ρ σ⁻¹ x)) = g (q x)
      rw [show q (ρ σ⁻¹ x) = Q.obj.ρ σ⁻¹ (q x) from rfl, ρ_apply_of_isSplit Q]
  let e : Module.Dual ℤ Q.obj ≃ₗ[ℤ] L.dual.obj.ρ.invariants :=
    LinearEquiv.ofBijective
      { toFun := fun g ↦ ⟨g.comp q, hpull g⟩
        map_add' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl)
        map_smul' := fun _ _ ↦ Subtype.ext (LinearMap.ext fun _ ↦ rfl) }
      ⟨fun g₁ g₂ h ↦ LinearMap.ext fun y ↦ by
          obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          exact LinearMap.congr_fun (congrArg Subtype.val h) x,
       fun ⟨f, hf⟩ ↦ ⟨(dualFixedAnnihilator L).toSubmodule.liftQ f
          (fun x hx ↦ (mem_dualFixedAnnihilator_iff L x).mp
            (Subrepresentation.mem_toSubmodule.mp hx) f hf),
          Subtype.ext (LinearMap.ext fun _ ↦ rfl)⟩⟩
  rw [kRank_def, finrank_int_congr'' _ L.dual.obj.ρ.invariants.module, ← e.finrank_eq]
  have hd : Module.finrank ℤ (Module.Dual ℤ Q.obj) = Module.finrank ℤ Q.obj :=
    (finrank_int_congr'' _ Q.dual.obj.hV2).symm.trans
      ((finrank_dual Q).trans (finrank_int_congr'' _ _))
  exact (finrank_int_congr'' _ _).trans (hd.trans (finrank_maximalSplitQuotient L))

/-- `maximalAnisotropicQuotient M = M / M^{Γ_k}` is always `k`-anisotropic. -/
instance instIsAnisotropicMaximalAnisotropicQuotient (M : GaloisLatticeCat k) :
    IsAnisotropic (maximalAnisotropicQuotient M) := by
  refine with_std_module (fun N ↦ IsAnisotropic (maximalAnisotropicQuotient N))
    (fun V _ ρ hM ↦ ?_) M
  let L : GaloisLatticeCat k := ⟨Rep.of ρ, hM⟩
  let _ : Module.Free ℤ V := instModuleFree k L
  let _ := instIsSaturatedFixedSubrepresentation L
  rw [isAnisotropic_def, Submodule.eq_bot_iff]; intro q hq
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [Submodule.Quotient.mk_eq_zero, fixedSubrepresentation_toSubmodule L, ρ.mem_invariants]
  intro σ
  have hdiff : ρ σ x - x ∈ ρ.invariants := by
    have hqσ := ((L.quotient (fixedSubrepresentation L)).obj.ρ.mem_invariants
      (Submodule.Quotient.mk x)).mp hq σ
    change Submodule.Quotient.mk (ρ σ x) = Submodule.Quotient.mk x at hqσ
    rwa [Submodule.Quotient.eq, fixedSubrepresentation_toSubmodule L] at hqσ
  have hnorm0 : reynoldsNorm L (ρ σ x - x) = 0 := by
    rw [map_sub, reynoldsNorm_ρ_apply L, sub_self]
  rw [reynoldsNorm_of_mem_invariants L hdiff] at hnorm0
  exact sub_eq_zero.mp ((smul_eq_zero.mp hnorm0).resolve_left (actionQuotient_card_ne_zero L))

/-- Rank additivity `rk_ℤ(M) = kRank M + rk_ℤ(maximalAnisotropicQuotient M)`. -/
theorem finrank_eq_kRank_add_finrank_maximalAnisotropicQuotient (M : GaloisLatticeCat k) :
    Module.finrank ℤ M.obj = kRank M + Module.finrank ℤ (maximalAnisotropicQuotient M).obj := by
  have h := M.finrank_eq_add_finrank_quotient (fixedSubrepresentation M)
  have h1 : Module.finrank ℤ (fixedSubrepresentation M).toSubmodule = kRank M := by
    rw [fixedSubrepresentation_toSubmodule, kRank_def]
  exact h.trans (congrArg₂ (· + ·) h1 rfl)

/-- Universal-property pairing of two morphisms into a binary product in `GaloisLatticeCat k`. -/
noncomputable def prodLift {M A B : GaloisLatticeCat k} (f : M ⟶ A) (g : M ⟶ B) :
    M ⟶ A.prod B :=
  ObjectProperty.homMk (repProdLift.{0, u, u} f.hom g.hom)

/-- Canonical `Γ_k`-equivariant homomorphism `M ⟶ M_s ⊕ M_a` into the product of the maximal split
and maximal anisotropic quotient lattices. -/
noncomputable def splitAnisotropicHom (M : GaloisLatticeCat k) :
    M ⟶ (maximalSplitQuotient M).prod (maximalAnisotropicQuotient M) :=
  prodLift (ObjectProperty.homMk (repQuotientMk.{0, u, u} M.obj (dualFixedAnnihilator M)))
    (ObjectProperty.homMk (repQuotientMk.{0, u, u} M.obj (fixedSubrepresentation M)))

/-- `splitAnisotropicHom M : M ⟶ M_s ⊕ M_a` is injective with finite cokernel. -/
theorem splitAnisotropicHom_injective_and_finite_quotient (M : GaloisLatticeCat k) :
    Function.Injective (splitAnisotropicHom M).hom.hom ∧
      Finite (((maximalSplitQuotient M).prod (maximalAnisotropicQuotient M)).obj ⧸
        AddSubgroup.closure (Set.range (splitAnisotropicHom M).hom.hom)) := by
  refine with_std_module (fun N ↦
    Function.Injective (splitAnisotropicHom N).hom.hom ∧
      Finite (((maximalSplitQuotient N).prod (maximalAnisotropicQuotient N)).obj ⧸
        AddSubgroup.closure (Set.range (splitAnisotropicHom N).hom.hom)))
    (fun V _ ρ hM ↦ ?_) M
  let L : GaloisLatticeCat k := ⟨Rep.of ρ, hM⟩
  let P := (maximalSplitQuotient L).prod (maximalAnisotropicQuotient L)
  let _ : Module.Free ℤ V := instModuleFree k L
  let _ : Module.Finite ℤ V := instModuleFinite k L
  let _ : Module.Free ℤ P.obj := instModuleFree k P
  let _ : Module.Finite ℤ P.obj := instModuleFinite k P
  let φ : V →ₗ[ℤ] P.obj := AddMonoidHom.toIntLinearMap
    { toFun := (splitAnisotropicHom L).hom.hom
      map_zero' := map_zero _
      map_add' := map_add _ }
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    have hx' : ((dualFixedAnnihilator L).toSubmodule.mkQ x,
        (fixedSubrepresentation L).toSubmodule.mkQ x) = (0, 0) := LinearMap.mem_ker.mp hx
    have hx1 : (dualFixedAnnihilator L).toSubmodule.mkQ x = 0 := congrArg Prod.fst hx'
    have hx2 : (fixedSubrepresentation L).toSubmodule.mkQ x = 0 := congrArg Prod.snd hx'
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx1 hx2
    rw [fixedSubrepresentation_toSubmodule L] at hx2
    have hbot : x ∈ ρ.invariants ⊓ (dualFixedAnnihilator L).toSubmodule := ⟨hx2, hx1⟩
    rwa [invariants_inf_dualFixedAnnihilator L] at hbot
  have hrk_P : Module.finrank ℤ P.obj = Module.finrank ℤ V := by
    rw [finrank_prod, finrank_maximalSplitQuotient,
      finrank_eq_kRank_add_finrank_maximalAnisotropicQuotient L]
  let R : Submodule ℤ P.obj := LinearMap.range φ
  let _ : Module.Free ℤ R := R.free_of_isPrincipalIdealRing
  have hrk_R : Module.finrank ℤ R = Module.finrank ℤ P.obj :=
    (LinearEquiv.ofInjective φ hinj).finrank_eq.symm.trans hrk_P.symm
  let _ : Finite (P.obj ⧸ R.toAddSubgroup) := Submodule.finiteQuotientOfFreeOfRankEq R hrk_R
  have hcl : R.toAddSubgroup = AddSubgroup.closure (Set.range (splitAnisotropicHom L).hom.hom) := by
    ext y; rw [Submodule.mem_toAddSubgroup, LinearMap.mem_range]
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨x, rfl⟩; exact AddSubgroup.subset_closure ⟨x, rfl⟩
    · refine AddSubgroup.closure_induction (fun z hz ↦ ?_) ⟨0, map_zero φ⟩
        (fun u v _ _ ⟨x, hx⟩ ⟨w, hw⟩ ↦ ⟨x + w, by rw [map_add, hx, hw]⟩)
        (fun u _ ⟨x, hx⟩ ↦ ⟨-x, by rw [map_neg, hx]⟩) hy
      obtain ⟨x, rfl⟩ := hz; exact ⟨x, rfl⟩
  refine ⟨hinj, Finite.of_equiv (P.obj ⧸ R.toAddSubgroup) (QuotientAddGroup.congr R.toAddSubgroup
    (AddSubgroup.closure (Set.range (splitAnisotropicHom L).hom.hom))
    (AddEquiv.refl P.obj) (by rw [hcl]; exact AddSubgroup.map_id _)).toEquiv⟩

end ReynoldsAndSublattices

end TauCeti.GaloisLatticeCat

/-! ### 2. Maximal Split and Anisotropic Subtori, Central Isogeny, and Concrete Tori -/

namespace TauCeti.TorusCommHopfAlgCat

section SubtoriAndIsogeny

open TauCeti

universe u
variable {k : Type u} [Field k]

private noncomputable def tensorBialgEquiv {R A₁ A₂ B₁ B₂ : Type*} [CommSemiring R]
    [Semiring A₁] [Bialgebra R A₁] [Semiring A₂] [Bialgebra R A₂]
    [Semiring B₁] [Bialgebra R B₁] [Semiring B₂] [Bialgebra R B₂]
    (e₁ : A₁ ≃ₐc[R] A₂) (e₂ : B₁ ≃ₐc[R] B₂) : A₁ ⊗[R] B₁ ≃ₐc[R] A₂ ⊗[R] B₂ :=
  BialgEquiv.ofBijective (Bialgebra.TensorProduct.map e₁.toBialgHom e₂.toBialgHom) <| by
    have hmap : Algebra.TensorProduct.map e₁.toAlgEquiv.toAlgHom e₂.toAlgEquiv.toAlgHom =
        (Bialgebra.TensorProduct.map e₁.toBialgHom e₂.toBialgHom).toAlgHom := by
      apply Algebra.TensorProduct.ext'; intro a b; rfl
    rw [← BialgHom.coe_toAlgHom, ← hmap]
    exact Algebra.TensorProduct.map_bijective e₁.bijective e₂.bijective

/-- Direct product of two algebraic `k`-tori `S` and `T` (represented contravariantly by the tensor
product of their coordinate Hopf algebras). -/
noncomputable def prod (S T : TorusCommHopfAlgCat k) : TorusCommHopfAlgCat k :=
  ⟨FiniteTypeCommHopfAlgCat.tensorProduct S.obj T.obj, by
    let K := AlgebraicClosure k
    obtain ⟨n₁, ⟨i₁⟩⟩ := (torusCommHopfAlgProperty_iff k S.obj).mp S.property
    obtain ⟨n₂, ⟨i₂⟩⟩ := (torusCommHopfAlgProperty_iff k T.obj).mp T.property
    let G₁ := SplitTorus.characterGroup (ULift.{u} (Fin n₁))
    let G₂ := SplitTorus.characterGroup (ULift.{u} (Fin n₂))
    let G₁₂ : FGCommGrpCat.{u} := FGCommGrpCat.of (G₁ × G₂)
    let _ : IsMulTorsionFree G₁₂ := inferInstanceAs (IsMulTorsionFree (G₁ × G₂))
    let e_tens : FiniteTypeCommHopfAlgCat.tensorProduct
          (FiniteTypeCommHopfAlgCat.baseChange (K := K) S.obj)
          (FiniteTypeCommHopfAlgCat.baseChange (K := K) T.obj) ≅
        DiagonalizableGroup.coordinateRing K G₁₂ :=
      ObjectProperty.isoMk _ <| _root_.CommHopfAlgCat.isoMk <|
        ((tensorBialgEquiv
            (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i₁.symm))
            (_root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i₂.symm))).trans
          (TauCeti.MonoidAlgebra.prodTensorBialgEquiv K).symm)
    exact torusCommHopfAlgProperty.of_baseChange_iso_coordinateRing k K
      (FiniteTypeCommHopfAlgCat.tensorProduct S.obj T.obj) G₁₂
      (FiniteTypeCommHopfAlgCat.baseChangeTensorProductIso K S.obj T.obj ≪≫ e_tens)⟩

private noncomputable def prodInl (S T : TorusCommHopfAlgCat k) : S ⟶ S.prod T :=
  ObjectProperty.homMk (FiniteTypeCommHopfAlgCat.includeLeft S.obj T.obj)

private noncomputable def prodInr (S T : TorusCommHopfAlgCat k) : T ⟶ S.prod T :=
  ObjectProperty.homMk (FiniteTypeCommHopfAlgCat.includeRight S.obj T.obj)

private noncomputable def prodFst (S T : TorusCommHopfAlgCat k) : S.prod T ⟶ S :=
  ObjectProperty.homMk <|
    let _ : Algebra.FiniteType k (S.obj ⊗[k] T.obj) :=
      FiniteTypeCommHopfAlgCat.tensorProduct_finiteType S.obj T.obj
    FiniteTypeCommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectLeft (R := k))

private noncomputable def prodSnd (S T : TorusCommHopfAlgCat k) : S.prod T ⟶ T :=
  ObjectProperty.homMk <|
    let _ : Algebra.FiniteType k (S.obj ⊗[k] T.obj) :=
      FiniteTypeCommHopfAlgCat.tensorProduct_finiteType S.obj T.obj
    FiniteTypeCommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectRight (R := k))

/-- Rank of a product of algebraic `k`-tori: `rank (S.prod T) = rank S + rank T`. -/
@[simp, grind =]
theorem rank_prod (S T : TorusCommHopfAlgCat k) : rank (S.prod T) = rank S + rank T := by
  let K := AlgebraicClosure k
  obtain ⟨n₁, ⟨i₁⟩⟩ := (torusCommHopfAlgProperty_iff k S.obj).mp S.property
  obtain ⟨n₂, ⟨i₂⟩⟩ := (torusCommHopfAlgProperty_iff k T.obj).mp T.property
  let G₁ := SplitTorus.characterGroup (ULift.{u} (Fin n₁))
  let G₂ := SplitTorus.characterGroup (ULift.{u} (Fin n₂))
  have hrk (X : TorusCommHopfAlgCat k) (G : FGCommGrpCat.{u})
      (e : MonoidAlgebra K G ≃ₐc[K] K ⊗[k] X.obj) :
      rank X = Module.finrank ℤ (Additive G) := by
    let eqv : CommHopfAlgCat.additiveCharacterGroup X.obj.obj ≃ₗ[ℤ] Additive G :=
      ((e.symm.mapGroupLike.trans (TauCeti.MonoidAlgebra.groupLikeEquiv (R := K)
        (H := G))).toAdditive).toIntLinearEquiv
    rw [rank_def, characterLatticeFunctor_obj_obj]; exact eqv.finrank_eq
  let e₁ : MonoidAlgebra K G₁ ≃ₐc[K] K ⊗[k] S.obj :=
    _root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i₁)
  let e₂ : MonoidAlgebra K G₂ ≃ₐc[K] K ⊗[k] T.obj :=
    _root_.CommHopfAlgCat.ofIso ((ObjectProperty.ι _).mapIso i₂)
  let G₁₂ : FGCommGrpCat.{u} := FGCommGrpCat.of (G₁ × G₂)
  let e₁₂ : MonoidAlgebra K G₁₂ ≃ₐc[K] K ⊗[k] (S.prod T).obj :=
    (TauCeti.MonoidAlgebra.prodTensorBialgEquiv K).trans
      ((tensorBialgEquiv e₁ e₂).trans
        (Bialgebra.TensorProduct.baseChangeTensorBialgEquiv k K S.obj T.obj).symm)
  rw [hrk (S.prod T) G₁₂ e₁₂, hrk S G₁ e₁, hrk T G₂ e₂]
  let ep : Additive G₁₂ ≃ₗ[ℤ] Additive G₁ × Additive G₂ :=
    AddEquiv.toIntLinearEquiv (AddEquiv.prodAdditive G₁ G₂)
  let eA₁ : Additive G₁ ≃ₗ[ℤ] (ULift.{u} (Fin n₁) →₀ ℤ) :=
    (AddEquiv.additiveMultiplicative (ULift.{u} (Fin n₁) →₀ ℤ)).toIntLinearEquiv
  let eA₂ : Additive G₂ ≃ₗ[ℤ] (ULift.{u} (Fin n₂) →₀ ℤ) :=
    (AddEquiv.additiveMultiplicative (ULift.{u} (Fin n₂) →₀ ℤ)).toIntLinearEquiv
  let _ : Module.Free ℤ (Additive G₁) := Module.Free.of_equiv eA₁.symm
  let _ : Module.Finite ℤ (Additive G₁) := Module.Finite.equiv eA₁.symm
  let _ : Module.Free ℤ (Additive G₂) := Module.Free.of_equiv eA₂.symm
  let _ : Module.Finite ℤ (Additive G₂) := Module.Finite.equiv eA₂.symm
  rw [ep.finrank_eq, Module.finrank_prod]

/-- Canonical isomorphism `X^*(S × T) ≅ X^*(S) ⊕ X^*(T)` in `GaloisLatticeCat k`. -/
noncomputable def characterLatticeProdIso (S T : TorusCommHopfAlgCat k) :
    (characterLatticeFunctor (k := k)).obj (S.prod T) ≅
      ((characterLatticeFunctor (k := k)).obj S).prod
        ((characterLatticeFunctor (k := k)).obj T) := by
  let F := characterLatticeFunctor (k := k)
  let θ := GaloisLatticeCat.prodLift (F.map (prodFst S T)) (F.map (prodSnd S T))
  have hinl_fst : prodInl S T ≫ prodFst S T = 𝟙 S := by
    apply ObjectProperty.hom_ext; apply FiniteTypeCommHopfAlgCat.hom_ext
    ext x; exact DFunLike.congr_fun Bialgebra.TensorProduct.projectLeft_comp_includeLeft x
  have hinr_snd : prodInr S T ≫ prodSnd S T = 𝟙 T := by
    apply ObjectProperty.hom_ext; apply FiniteTypeCommHopfAlgCat.hom_ext
    ext x; exact DFunLike.congr_fun Bialgebra.TensorProduct.projectRight_comp_includeRight x
  have htriv {X Y : TorusCommHopfAlgCat k} (f : X ⟶ Y)
      (hf : ∀ x : X.obj,
        FiniteTypeCommHopfAlgCat.toBialgHom f.hom x = algebraMap k Y.obj (Coalgebra.counit x)) :
      F.map f = ObjectProperty.homMk (0 : (F.obj X).obj ⟶ (F.obj Y).obj) := by
    apply ObjectProperty.hom_ext; apply Rep.hom_ext; apply Representation.IntertwiningMap.ext
    apply LinearMap.ext; intro x; simp only [ObjectProperty.homMk_hom]
    have h0 : CommHopfAlgCat.geometricCharacterMap f.hom.hom = 1 := by
      apply MonoidHom.ext; intro g; apply _root_.GroupLike.val_injective
      rw [CommHopfAlgCat.val_geometricCharacterMap, CommHopfAlgCat.hom_baseChangeMap]
      change (Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
        (FiniteTypeCommHopfAlgCat.toBialgHom f.hom)) g.val = 1
      have hval (z : AlgebraicClosure k ⊗[k] X.obj) :
          (Bialgebra.TensorProduct.map (BialgHom.id (AlgebraicClosure k) (AlgebraicClosure k))
            (FiniteTypeCommHopfAlgCat.toBialgHom f.hom)) z =
            algebraMap (AlgebraicClosure k) (AlgebraicClosure k ⊗[k] Y.obj)
              (Coalgebra.counit z) := by
        induction z using TensorProduct.inductionOn with
        | add u v hu hv => simp only [map_add, hu, hv]
        | tmul c a =>
          rw [Bialgebra.TensorProduct.map_tmul, BialgHom.id_apply, hf a,
            _root_.TensorProduct.counit_tmul, Algebra.algebraMap_eq_smul_one,
            TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          rfl
      rw [hval g.val, g.isGroupLikeElem_val.counit_eq_one, map_one]
    have hrep0 : CommHopfAlgCat.geometricCharacterRepresentationMap f.hom.hom = 0 := by
      apply Rep.hom_ext; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro y
      simp only [Representation.IntertwiningMap.toLinearMap_apply]
      apply (Additive.toMul (α := CommHopfAlgCat.geometricCharacterGroup Y.obj.obj)).injective
      exact (congrArg Additive.toMul
        (CommHopfAlgCat.geometricCharacterRepresentationMap_hom_apply f.hom.hom y)).trans
        ((CommHopfAlgCat.toMul_additiveCharacterMap f.hom.hom y).trans
          (DFunLike.congr_fun h0 (Additive.toMul y)))
    have hfh := congrArg (fun φ : (F.obj X).obj ⟶ (F.obj Y).obj ↦ φ.hom x)
      (characterLatticeFunctor_map_hom f)
    change (F.map f).hom.hom x = 0; rw [hfh]; simp [hrep0]
  have hinl_snd : F.map (prodInl S T ≫ prodSnd S T) = ObjectProperty.homMk 0 :=
    htriv _ fun x ↦ by
      let _ : Algebra.FiniteType k (S.obj ⊗[k] T.obj) :=
        FiniteTypeCommHopfAlgCat.tensorProduct_finiteType S.obj T.obj
      change (FiniteTypeCommHopfAlgCat.toBialgHom
        (FiniteTypeCommHopfAlgCat.includeLeft S.obj T.obj ≫
          FiniteTypeCommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectRight (R := k)))) x = _
      rw [FiniteTypeCommHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply,
        FiniteTypeCommHopfAlgCat.toBialgHom_ofHom, FiniteTypeCommHopfAlgCat.includeLeft_apply,
        Bialgebra.TensorProduct.projectRight_tmul, Algebra.algebraMap_eq_smul_one]
  have hinr_fst : F.map (prodInr S T ≫ prodFst S T) = ObjectProperty.homMk 0 :=
    htriv _ fun y ↦ by
      let _ : Algebra.FiniteType k (S.obj ⊗[k] T.obj) :=
        FiniteTypeCommHopfAlgCat.tensorProduct_finiteType S.obj T.obj
      change (FiniteTypeCommHopfAlgCat.toBialgHom
        (FiniteTypeCommHopfAlgCat.includeRight S.obj T.obj ≫
          FiniteTypeCommHopfAlgCat.ofHom (Bialgebra.TensorProduct.projectLeft (R := k)))) y = _
      rw [FiniteTypeCommHopfAlgCat.toBialgHom_comp, BialgHom.comp_apply,
        FiniteTypeCommHopfAlgCat.toBialgHom_ofHom, FiniteTypeCommHopfAlgCat.includeRight_apply,
        Bialgebra.TensorProduct.projectLeft_tmul, Algebra.algebraMap_eq_smul_one]
  have hθ_surj : Function.Surjective θ.hom.hom := fun ⟨x, y⟩ ↦
    ⟨(F.map (prodInl S T)).hom.hom x + (F.map (prodInr S T)).hom.hom y, Prod.ext
      (by
        have h1 : (F.map (prodInl S T) ≫ F.map (prodFst S T)).hom.hom x = x := by
          rw [← F.map_comp, hinl_fst, F.map_id]; rfl
        have h2 : (F.map (prodInr S T) ≫ F.map (prodFst S T)).hom.hom y = 0 := by
          rw [← F.map_comp, hinr_fst]; rfl
        change (F.map (prodFst S T)).hom.hom
          ((F.map (prodInl S T)).hom.hom x + (F.map (prodInr S T)).hom.hom y) = x
        rw [map_add]; exact (congrArg₂ (· + ·) h1 h2).trans (add_zero x))
      (by
        have h1 : (F.map (prodInl S T) ≫ F.map (prodSnd S T)).hom.hom x = 0 := by
          rw [← F.map_comp, hinl_snd]; rfl
        have h2 : (F.map (prodInr S T) ≫ F.map (prodSnd S T)).hom.hom y = y := by
          rw [← F.map_comp, hinr_snd, F.map_id]; rfl
        change (F.map (prodSnd S T)).hom.hom
          ((F.map (prodInl S T)).hom.hom x + (F.map (prodInr S T)).hom.hom y) = y
        rw [map_add]; exact (congrArg₂ (· + ·) h1 h2).trans (zero_add y))⟩
  let A := F.obj (S.prod T); let B := (F.obj S).prod (F.obj T)
  let _ : @Module.Free ℤ A.obj _ _ A.obj.hV2 :=
    ((galoisLatticeProperty_iff_isOpen_ker A.obj).mp A.property).1.1
  let _ : @Module.Finite ℤ A.obj _ _ A.obj.hV2 :=
    ((galoisLatticeProperty_iff_isOpen_ker A.obj).mp A.property).1.2
  let _ : @Module.Free ℤ B.obj _ _ B.obj.hV2 :=
    ((galoisLatticeProperty_iff_isOpen_ker B.obj).mp B.property).1.1
  have hrk_eq : @Module.finrank ℤ A.obj _ _ A.obj.hV2 =
      @Module.finrank ℤ B.obj _ _ B.obj.hV2 := by
    have hp := rank_prod S T
    rw [rank_def, rank_def, rank_def] at hp
    exact (GaloisLatticeCat.finrank_int_congr'' A.obj.hV2 _).trans
      (hp.trans ((GaloisLatticeCat.finrank_prod (F.obj S) (F.obj T)).symm.trans
        (GaloisLatticeCat.finrank_int_congr'' _ B.obj.hV2)))
  exact ObjectProperty.isoMk (galoisLatticeProperty k) <|
    repIsoOfBijective.{0, u, u} θ.hom
      (repBijective_of_surjective_of_finrank_eq.{0, u, u} θ.hom hθ_surj hrk_eq)

/-- The **maximal `k`-split subtorus** `T_s ⊆ T`, corresponding contravariantly to
`GaloisLatticeCat.maximalSplitQuotient X^*(T)` under the arbitrary-field torus equivalence. -/
noncomputable def maximalSplitSubtorus (T : TorusCommHopfAlgCat k) :
    TorusCommHopfAlgCat k :=
  (characterLatticeFunctor (k := k)).objPreimage
    (GaloisLatticeCat.maximalSplitQuotient ((characterLatticeFunctor (k := k)).obj T))

/-- Canonical isomorphism `X^*(T_s) ≅ X^*(T)_s` in `GaloisLatticeCat k`. -/
noncomputable def characterLatticeMaximalSplitIso (T : TorusCommHopfAlgCat k) :
    (characterLatticeFunctor (k := k)).obj (maximalSplitSubtorus T) ≅
      GaloisLatticeCat.maximalSplitQuotient ((characterLatticeFunctor (k := k)).obj T) :=
  (characterLatticeFunctor (k := k)).objObjPreimageIso _

/-- The character lattice of `maximalSplitSubtorus T` is `k`-split. -/
instance instIsSplitCharacterLatticeMaximalSplitSubtorus (T : TorusCommHopfAlgCat k) :
    GaloisLatticeCat.IsSplit ((characterLatticeFunctor (k := k)).obj (maximalSplitSubtorus T)) :=
  GaloisLatticeCat.isSplit_of_iso (characterLatticeMaximalSplitIso T).symm inferInstance

private theorem finrank_obj_eq_of_iso {M N : GaloisLatticeCat k} (e : M ≅ N) :
    Module.finrank ℤ M.obj = Module.finrank ℤ N.obj := by
  let f := Representation.equivOfIso ((galoisLatticeProperty k).ι.mapIso e)
  exact (GaloisLatticeCat.finrank_int_congr'' _ M.obj.hV2).trans
    (f.toLinearEquiv.finrank_eq.trans (GaloisLatticeCat.finrank_int_congr'' N.obj.hV2 _))

/-- `rank (maximalSplitSubtorus T) = kRank T`. -/
@[simp, grind =]
theorem rank_maximalSplitSubtorus (T : TorusCommHopfAlgCat k) :
    rank (maximalSplitSubtorus T) = kRank T := by
  rw [rank_def, kRank_def]
  exact ((finrank_obj_eq_of_iso (characterLatticeMaximalSplitIso T)).trans
    (GaloisLatticeCat.finrank_int_congr'' _ _)).trans
    (GaloisLatticeCat.finrank_maximalSplitQuotient ((characterLatticeFunctor (k := k)).obj T))

/-- The **maximal `k`-anisotropic subtorus** `T_a ⊆ T`, corresponding contravariantly to
`GaloisLatticeCat.maximalAnisotropicQuotient X^*(T)` under the arbitrary-field torus equivalence. -/
noncomputable def maximalAnisotropicSubtorus (T : TorusCommHopfAlgCat k) :
    TorusCommHopfAlgCat k :=
  (characterLatticeFunctor (k := k)).objPreimage
    (GaloisLatticeCat.maximalAnisotropicQuotient ((characterLatticeFunctor (k := k)).obj T))

/-- Canonical isomorphism `X^*(T_a) ≅ X^*(T)_a` in `GaloisLatticeCat k`. -/
noncomputable def characterLatticeMaximalAnisotropicIso (T : TorusCommHopfAlgCat k) :
    (characterLatticeFunctor (k := k)).obj (maximalAnisotropicSubtorus T) ≅
      GaloisLatticeCat.maximalAnisotropicQuotient ((characterLatticeFunctor (k := k)).obj T) :=
  (characterLatticeFunctor (k := k)).objObjPreimageIso _

/-- `maximalAnisotropicSubtorus T` is `k`-anisotropic (`kRank = 0`). -/
theorem isAnisotropic_maximalAnisotropicSubtorus (T : TorusCommHopfAlgCat k) :
    IsAnisotropic (maximalAnisotropicSubtorus T) :=
  (isAnisotropic_def _).mpr
    (GaloisLatticeCat.isAnisotropic_of_iso (characterLatticeMaximalAnisotropicIso T).symm
      inferInstance)

/-- **Rank additivity** `rk(T) = rk_k(T) + rk(T_a)` (`= rk(T_s) + rk(T_a)`). -/
theorem rank_eq_kRank_add_rank_maximalAnisotropicSubtorus (T : TorusCommHopfAlgCat k) :
    rank T = kRank T + rank (maximalAnisotropicSubtorus T) := by
  rw [rank_def, kRank_def, rank_def (T := maximalAnisotropicSubtorus T),
    finrank_obj_eq_of_iso (characterLatticeMaximalAnisotropicIso T)]
  exact (GaloisLatticeCat.finrank_eq_kRank_add_finrank_maximalAnisotropicQuotient
    ((characterLatticeFunctor (k := k)).obj T)).trans
    (congrArg₂ (· + ·) rfl (GaloisLatticeCat.finrank_int_congr'' _ _))

private noncomputable def characterLatticeSplitAnisotropicProdIso (T : TorusCommHopfAlgCat k) :
    (GaloisLatticeCat.maximalSplitQuotient ((characterLatticeFunctor (k := k)).obj T)).prod
        (GaloisLatticeCat.maximalAnisotropicQuotient ((characterLatticeFunctor (k := k)).obj T)) ≅
      (characterLatticeFunctor (k := k)).obj
        ((maximalSplitSubtorus T).prod (maximalAnisotropicSubtorus T)) :=
  (ObjectProperty.isoMk (galoisLatticeProperty k)
      (repProdCongr.{0, u, u}
        ((galoisLatticeProperty k).ι.mapIso (characterLatticeMaximalSplitIso T).symm)
        ((galoisLatticeProperty k).ι.mapIso (characterLatticeMaximalAnisotropicIso T).symm)) :
    _ ≅ ((characterLatticeFunctor (k := k)).obj (maximalSplitSubtorus T)).prod
      ((characterLatticeFunctor (k := k)).obj (maximalAnisotropicSubtorus T))) ≪≫
    (characterLatticeProdIso (maximalSplitSubtorus T) (maximalAnisotropicSubtorus T)).symm

/-- Canonical coordinate morphism `T ⟶ T_s × T_a` (contravariantly the multiplication isogeny
`T_s × T_a → T`) obtained from `splitAnisotropicHom` via `torusCharacterLatticeFunctor_full`. -/
noncomputable def splitAnisotropicIsogeny (T : TorusCommHopfAlgCat k) :
    T ⟶ (maximalSplitSubtorus T).prod (maximalAnisotropicSubtorus T) :=
  let _ := HopfAlgebra.torusCharacterLatticeFunctor_full (k := k)
  (characterLatticeFunctor (k := k)).preimage
    (GaloisLatticeCat.splitAnisotropicHom ((characterLatticeFunctor (k := k)).obj T) ≫
      (characterLatticeSplitAnisotropicProdIso T).hom)

/-- **Central torus isogeny `T_s × T_a → T`**: the coordinate Hopf morphism underlying
`splitAnisotropicIsogeny T` is a central isogeny over any field `k`. -/
theorem isCentralIsogeny_splitAnisotropicIsogeny (T : TorusCommHopfAlgCat k) :
    CommHopfAlgCat.IsCentralIsogeny (splitAnisotropicIsogeny T).hom.hom := by
  let _ := HopfAlgebra.torusCharacterLatticeFunctor_full (k := k)
  let F := characterLatticeFunctor (k := k)
  let P := (maximalSplitSubtorus T).prod (maximalAnisotropicSubtorus T)
  let I := characterLatticeSplitAnisotropicProdIso T; let f := splitAnisotropicIsogeny T
  rw [(T.property.multiplicativeType k T.obj)
    |>.isCentralIsogeny_iff_geometricCharacterMap_injective_and_finite_quotient
      (P.property.multiplicativeType k P.obj)]
  have hmap : F.map f = GaloisLatticeCat.splitAnisotropicHom (F.obj T) ≫ I.hom :=
    F.map_preimage _
  obtain ⟨hinj₀, hfin₀⟩ :=
    GaloisLatticeCat.splitAnisotropicHom_injective_and_finite_quotient (F.obj T)
  let e_I := Representation.equivOfIso ((galoisLatticeProperty k).ι.mapIso I)
  let e_add : ((GaloisLatticeCat.maximalSplitQuotient (F.obj T)).prod
      (GaloisLatticeCat.maximalAnisotropicQuotient (F.obj T))).obj ≃+ (F.obj P).obj :=
    { toFun := e_I.toLinearEquiv
      invFun := e_I.symm.toLinearEquiv
      left_inv := e_I.symm_apply_apply
      right_inv := e_I.apply_symm_apply
      map_add' := map_add e_I.toLinearEquiv }
  let s := GaloisLatticeCat.splitAnisotropicHom (F.obj T)
  have heq : ∀ x, (F.map f).hom.hom x = e_add (s.hom.hom x) := fun x ↦ by rw [hmap]; rfl
  have hmap_inj : Function.Injective (F.map f).hom.hom := fun x y hxy ↦
    hinj₀ (e_add.injective ((heq x).symm.trans (hxy.trans (heq y))))
  have hmap_fin : Finite ((F.obj P).obj ⧸
      AddSubgroup.closure (Set.range (F.map f).hom.hom)) :=
    Finite.of_equiv _ (QuotientAddGroup.congr
      (AddSubgroup.closure (Set.range (F.map f).hom.hom))
      (AddSubgroup.closure (Set.range s.hom.hom)) e_add.symm (by
        rw [AddMonoidHom.map_closure]
        congr 1; ext z
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (e_add.symm_apply_apply _).symm.trans
            ((congrArg e_add.symm (heq x)).symm.trans hx)⟩,
          fun ⟨x, hx⟩ ↦ ⟨x, (congrArg e_add.symm (heq x)).trans
            ((e_add.symm_apply_apply _).trans hx)⟩⟩)).symm.toEquiv
  let iT := eqToIso (characterLatticeFunctor_obj_obj T)
  let iP := eqToIso (characterLatticeFunctor_obj_obj P)
  have hiT (y) : iT.hom.hom (iT.inv.hom y) = y :=
    congrArg (fun φ : CommHopfAlgCat.geometricCharacterRepresentation T.obj.obj ⟶
      CommHopfAlgCat.geometricCharacterRepresentation T.obj.obj ↦ φ.hom y) iT.inv_hom_id
  let eT : CommHopfAlgCat.geometricCharacterGroup T.obj.obj ≃ (F.obj T).obj :=
    { toFun := fun x ↦ iT.inv.hom (Additive.ofMul x)
      invFun := fun z ↦ (iT.hom.hom z).toMul
      left_inv := fun x ↦ congrArg Additive.toMul (hiT _)
      right_inv := fun z ↦
        congrArg (fun φ : (F.obj T).obj ⟶ (F.obj T).obj ↦ φ.hom z) iT.hom_inv_id }
  let eP : Additive (CommHopfAlgCat.geometricCharacterGroup P.obj.obj) ≃+ (F.obj P).obj :=
    { toFun := fun y ↦ iP.inv.hom y
      invFun := fun w ↦ iP.hom.hom w
      left_inv := fun y ↦ congrArg (fun φ :
        CommHopfAlgCat.geometricCharacterRepresentation P.obj.obj ⟶
        CommHopfAlgCat.geometricCharacterRepresentation P.obj.obj ↦ φ.hom y) iP.inv_hom_id
      right_inv := fun w ↦ congrArg (fun φ : (F.obj P).obj ⟶ (F.obj P).obj ↦ φ.hom w)
        iP.hom_inv_id
      map_add' := fun y₁ y₂ ↦ map_add iP.inv.hom y₁ y₂ }
  have hcomm (x : CommHopfAlgCat.geometricCharacterGroup T.obj.obj) :
      eP (Additive.ofMul (CommHopfAlgCat.geometricCharacterMap f.hom.hom x)) =
        (F.map f).hom.hom (eT x) := by
    let xA : CommHopfAlgCat.geometricCharacterRepresentation T.obj.obj := Additive.ofMul x
    have hf : (F.map f).hom.hom (iT.inv.hom xA) =
        iP.inv.hom ((CommHopfAlgCat.geometricCharacterRepresentationMap f.hom.hom).hom xA) := by
      have hcomp : iT.inv ≫ (F.map f).hom =
          CommHopfAlgCat.geometricCharacterRepresentationMap f.hom.hom ≫ iP.inv := by
        rw [characterLatticeFunctor_map_hom f]
        dsimp only [iT, iP]
        simp
      exact congrArg (fun φ : CommHopfAlgCat.geometricCharacterRepresentation T.obj.obj ⟶
        (F.obj P).obj ↦ φ.hom xA) hcomp
    have hrep : (CommHopfAlgCat.geometricCharacterRepresentationMap f.hom.hom).hom xA =
        Additive.ofMul (CommHopfAlgCat.geometricCharacterMap f.hom.hom x) := by
      apply (Additive.toMul (α := CommHopfAlgCat.geometricCharacterGroup P.obj.obj)).injective
      exact (congrArg Additive.toMul
        (CommHopfAlgCat.geometricCharacterRepresentationMap_hom_apply f.hom.hom xA)).trans
        (CommHopfAlgCat.toMul_additiveCharacterMap f.hom.hom xA)
    change iP.inv.hom (Additive.ofMul (CommHopfAlgCat.geometricCharacterMap f.hom.hom x)) =
      (F.map f).hom.hom (iT.inv.hom xA)
    rw [hf, hrep]; rfl
  refine ⟨fun x₁ x₂ hx ↦ eT.injective (hmap_inj ((hcomm x₁).symm.trans
    ((congrArg (fun z ↦ eP (Additive.ofMul z)) hx).trans (hcomm x₂)))),
    Finite.of_equiv _ (QuotientAddGroup.congr
      (CommHopfAlgCat.geometricCharacterMap f.hom.hom).range.toAddSubgroup
      (AddSubgroup.closure (Set.range (F.map f).hom.hom)) eP (by
        have hrng : (CommHopfAlgCat.geometricCharacterMap f.hom.hom).range.toAddSubgroup =
            AddSubgroup.closure
              (Set.range fun x : CommHopfAlgCat.geometricCharacterGroup T.obj.obj ↦
                Additive.ofMul (CommHopfAlgCat.geometricCharacterMap f.hom.hom x)) := by
          ext w
          change Additive.toMul w ∈ (CommHopfAlgCat.geometricCharacterMap f.hom.hom).range ↔ _
          rw [MonoidHom.mem_range]
          refine ⟨?_, fun hw ↦ ?_⟩
          · rintro ⟨x, hx⟩
            refine AddSubgroup.subset_closure ⟨x, ?_⟩
            exact (congrArg Additive.ofMul hx).trans (Additive.ofMul.apply_symm_apply w)
          · refine AddSubgroup.closure_induction (fun z hz ↦ ?_) ⟨1, by simp⟩
              (fun u v _ _ ⟨x, hx⟩ ⟨y, hy⟩ ↦ ⟨x * y, by simp [hx, hy]⟩)
              (fun u _ ⟨x, hx⟩ ↦ ⟨x⁻¹, by simp [hx]⟩) hw
            obtain ⟨x, rfl⟩ := hz; exact ⟨x, rfl⟩
        rw [hrng, AddMonoidHom.map_closure]
        congr 1; ext z
        simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
        exact ⟨fun ⟨x, hx⟩ ↦ ⟨eT x, (hcomm x).symm.trans hx⟩,
          fun ⟨y, hy⟩ ↦ ⟨eT.symm y, (hcomm (eT.symm y)).trans
            ((congrArg (F.map f).hom.hom (eT.apply_symm_apply y)).trans hy)⟩⟩)).symm.toEquiv⟩

end SubtoriAndIsogeny

end TauCeti.TorusCommHopfAlgCat

namespace HopfAlgebra

section ConcreteTorusWitnesses

open TauCeti

universe u

private theorem conjAe_ne_one : Complex.conjAe ≠ (1 : ℂ ≃ₐ[ℝ] ℂ) := fun h ↦ by
  have hI : (-Complex.I).im = Complex.I.im := by
    simpa using congrArg Complex.im (DFunLike.congr_fun h Complex.I)
  norm_num at hI

/-- The rank-`n` split torus `𝔾_{m,k}^n` over any field `k`. -/
@[expose] noncomputable def splitTorus (k : Type u) [Field k] (n : ℕ) :
    TorusCommHopfAlgCat k :=
  ⟨DiagonalizableGroup.coordinateRing k (SplitTorus.characterGroup (ULift.{u} (Fin n))),
    (SplitTorus.splitTorus_coordinateRing k (ULift.{u} (Fin n))).torus _ _⟩

/-- **Split torus witness `𝔾_{m,k}^n`**: has `rank = n`, `kRank = n`, and
`rank (maximalAnisotropicSubtorus (splitTorus k n)) = 0`. -/
theorem rank_and_kRank_splitTorus (k : Type u) [Field k] (n : ℕ) :
    TorusCommHopfAlgCat.rank (splitTorus k n) = n ∧
      TorusCommHopfAlgCat.kRank (splitTorus k n) = n ∧
      TorusCommHopfAlgCat.rank (TorusCommHopfAlgCat.maximalAnisotropicSubtorus (splitTorus k n)) =
        0 := by
  let e : CommHopfAlgCat.additiveCharacterGroup (splitTorus k n).obj.obj ≃ₗ[ℤ] (Fin n → ℤ) :=
    ((SplitTorus.characterLatticeEquiv k (ULift.{u} (Fin n))).toIntLinearEquiv.trans
      (Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift.{u} (Fin n)))).trans
      (LinearEquiv.funCongrLeft ℤ ℤ Equiv.ulift.symm)
  have hrk : TorusCommHopfAlgCat.rank (splitTorus k n) = n := by
    rw [TorusCommHopfAlgCat.rank_def, TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj]
    exact e.finrank_eq.trans (Module.finrank_fin_fun ℤ)
  have hsplit : GaloisLatticeCat.IsSplit
      ((TorusCommHopfAlgCat.characterLatticeFunctor (k := k)).obj (splitTorus k n)) := by
    rw [GaloisLatticeCat.isSplit_iff]; intro σ; apply LinearMap.ext; intro x
    let i := eqToIso (TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj (splitTorus k n))
    apply (Representation.equivOfIso i).toLinearEquiv.injective
    change i.hom.hom (((TorusCommHopfAlgCat.characterLatticeFunctor (k := k)).obj
        (splitTorus k n)).obj.ρ σ x) = i.hom.hom x
    have hi : i.hom.hom (((TorusCommHopfAlgCat.characterLatticeFunctor (k := k)).obj
        (splitTorus k n)).obj.ρ σ x) =
        (CommHopfAlgCat.geometricCharacterRepresentation (splitTorus k n).obj.obj).ρ σ
          (i.hom.hom x) :=
      LinearMap.congr_fun (i.hom.hom.isIntertwining' σ) x
    rw [hi]
    exact SplitTorus.smul_characterLattice_eq_self k (ULift.{u} (Fin n)) σ (i.hom.hom x)
  have hkrk : TorusCommHopfAlgCat.kRank (splitTorus k n) = n := by
    rw [TorusCommHopfAlgCat.kRank_def,
      (GaloisLatticeCat.isSplit_iff_kRank_eq_finrank _).mp hsplit, ← TorusCommHopfAlgCat.rank_def,
      hrk]
  have ha := TorusCommHopfAlgCat.rank_eq_kRank_add_rank_maximalAnisotropicSubtorus (splitTorus k n)
  rw [hrk, hkrk] at ha
  exact ⟨hrk, hkrk, by omega⟩

/-- Sign representation of `Gal(ℂ/ℝ)` on `ℤ` (`1 ↦ 1`, `conjAe ↦ -1`). -/
@[expose] noncomputable def realCircleSignRep : Representation ℤ (ℂ ≃ₐ[ℝ] ℂ) ℤ := by
  classical
  exact
    { toFun := fun σ ↦ (if σ = 1 then (1 : ℤ) else -1) • LinearMap.id
      map_one' := by simp; rfl
      map_mul' := fun σ τ ↦ by
        have htwo (g : ℂ ≃ₐ[ℝ] ℂ) : g = 1 ∨ g = Complex.conjAe := by
          rcases Complex.real_algHom_eq_id_or_conj g with h | h
          · left; exact AlgEquiv.coe_toAlgHom_injective h
          · right; exact AlgEquiv.coe_toAlgHom_injective h
        have hsq : Complex.conjAe * Complex.conjAe = 1 := AlgEquiv.ext fun _ ↦ by simp
        rcases htwo σ with rfl | rfl <;> rcases htwo τ with rfl | rfl <;>
          exact LinearMap.ext fun _ ↦ by simp [conjAe_ne_one, hsq] }

/-- The **real norm-one circle torus** `R^{(1)}_{ℂ/ℝ} 𝔾_m`, descended from the sign action of
`Gal(ℂ/ℝ)` on `ℤ`. -/
@[expose] noncomputable def realCircleTorus : TorusCommHopfAlgCat ℝ :=
  ⟨GaloisDescent.descendedCoordinateRing (k := ℝ) (L := ℂ) realCircleSignRep,
    GaloisDescent.torusCommHopfAlgProperty_descendedCoordinateRing realCircleSignRep⟩

/-- **Real norm-one circle witness**: `realCircleTorus` has rank `1`, `ℝ`-rank `0` (hence is
`ℝ`-anisotropic), and real points of the norm-one subgroup of `Res_{ℂ/ℝ} 𝔾_m` are the unit
circle `‖z‖ = 1`. -/
theorem rank_and_anisotropic_realCircleTorus :
    TorusCommHopfAlgCat.rank realCircleTorus = 1 ∧
      TorusCommHopfAlgCat.kRank realCircleTorus = 0 ∧
      TorusCommHopfAlgCat.IsAnisotropic realCircleTorus ∧
      ∀ u : (ℂ ⊗[ℝ] ℝ)ˣ,
        u ∈ NormTorus.normOne ℝ ℂ ℝ ↔ ‖_root_.Algebra.TensorProduct.rid ℝ ℝ ℂ u‖ = 1 := by
  let _ : Algebra ℂ (AlgebraicClosure ℝ) :=
    (IsAlgClosed.lift (R := ℝ) (S := ℂ) (M := AlgebraicClosure ℝ)).toAlgebra
  let _ : IsScalarTower ℝ ℂ (AlgebraicClosure ℝ) :=
    IsScalarTower.of_algebraMap_eq fun x ↦
      ((IsAlgClosed.lift (R := ℝ) (S := ℂ) (M := AlgebraicClosure ℝ)).commutes x).symm
  let eqv := GaloisDescent.groupAlgebraInvariantsGeometricCharacterEquiv
    (k := ℝ) (L := ℂ) (K := AlgebraicClosure ℝ) realCircleSignRep
  let e : CommHopfAlgCat.additiveCharacterGroup realCircleTorus.obj.obj ≃ₗ[ℤ] ℤ :=
    (eqv.toAdditive.trans (AddEquiv.additiveMultiplicative ℤ)).toIntLinearEquiv
  have hrk : TorusCommHopfAlgCat.rank realCircleTorus = 1 := by
    rw [TorusCommHopfAlgCat.rank_def, TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj]
    exact e.finrank_eq.trans (Module.finrank_self ℤ)
  have hbot : ((TorusCommHopfAlgCat.characterLatticeFunctor (k := ℝ)).obj
      realCircleTorus).obj.ρ.invariants = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro x hx
    let i := eqToIso (TorusCommHopfAlgCat.characterLatticeFunctor_obj_obj realCircleTorus)
    let x' : CommHopfAlgCat.additiveCharacterGroup realCircleTorus.obj.obj := i.hom.hom x
    let σ : Field.absoluteGaloisGroup ℝ := Complex.conjAe.liftNormal (AlgebraicClosure ℝ)
    have hστ (a : ℂ) : (Field.absoluteGaloisGroup.toAlgEquiv σ) (algebraMap ℂ _ a) =
        algebraMap ℂ _ (Complex.conjAe a) :=
      Complex.conjAe.liftNormal_commutes (AlgebraicClosure ℝ) a
    have hsmul := GaloisDescent.groupAlgebraInvariantsGeometricCharacterEquiv_smul
      (K := AlgebraicClosure ℝ) realCircleSignRep
      (Field.absoluteGaloisGroup.toAlgEquiv σ) Complex.conjAe hστ x'.toMul
    have hfix : ((TorusCommHopfAlgCat.characterLatticeFunctor (k := ℝ)).obj
        realCircleTorus).obj.ρ σ x = x :=
      (((TorusCommHopfAlgCat.characterLatticeFunctor (k := ℝ)).obj
        realCircleTorus).obj.ρ.mem_invariants x).mp hx σ
    have hfix' : (CommHopfAlgCat.geometricCharacterRepresentation realCircleTorus.obj.obj).ρ σ
        x' = x' := by
      have hi := Representation.IntertwiningMap.isIntertwining _ _ i.hom.hom σ x
      rw [hfix] at hi; exact hi.symm
    have h1 : σ • x'.toMul = x'.toMul := by
      rw [CommHopfAlgCat.geometricCharacterRepresentation_ρ_apply] at hfix'
      exact congrArg Additive.toMul hfix'
    have h1' : (Field.absoluteGaloisGroup.toAlgEquiv σ) • x'.toMul = x'.toMul := by
      apply _root_.GroupLike.val_injective
      rw [ScalarAut.val_smul]
      exact (CommHopfAlgCat.val_smul σ x'.toMul).symm.trans (congrArg _root_.GroupLike.val h1)
    have hn' : eqv x'.toMul =
        Multiplicative.ofAdd (realCircleSignRep Complex.conjAe (eqv x'.toMul).toAdd) :=
      (congrArg eqv h1').symm.trans hsmul
    have hn : realCircleSignRep Complex.conjAe (eqv x'.toMul).toAdd = (eqv x'.toMul).toAdd := by
      simpa using congrArg Multiplicative.toAdd hn'.symm
    simp [realCircleSignRep, conjAe_ne_one] at hn
    have he0 : e x' = 0 := by
      change (eqv x'.toMul).toAdd = 0
      omega
    have hx'0 : x' = 0 := e.injective (he0.trans (map_zero e).symm)
    exact (Representation.equivOfIso i).toLinearEquiv.injective
      (hx'0.trans (map_zero (Representation.equivOfIso i).toLinearEquiv).symm)
  have hanis : TorusCommHopfAlgCat.IsAnisotropic realCircleTorus := by
    rw [TorusCommHopfAlgCat.isAnisotropic_def, GaloisLatticeCat.isAnisotropic_def]; exact hbot
  exact ⟨hrk, (TorusCommHopfAlgCat.isAnisotropic_iff_kRank_eq_zero _).mp hanis, hanis,
    fun u ↦ NormTorus.mem_normOne_complex_iff⟩

end ConcreteTorusWitnesses

end HopfAlgebra
