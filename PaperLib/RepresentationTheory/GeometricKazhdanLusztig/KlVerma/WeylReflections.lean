module

public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Isomorphism
public import TauCeti.Algebra.Lie.Weights.InvariantForm
public import TauCeti.LinearAlgebra.RootSystem.Inversions.Exchange
public import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
public import TauCeti.RepresentationTheory.SymmetricAlgebra.Hyperplane.Jacobian
public import TauCeti.RepresentationTheory.SymmetricAlgebra.ShephardTodd

import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# Weyl Action on `S(H)`, Pseudoreflection Classification, and the Weyl Discriminant

For a finite-dimensional Lie algebra `L` with non-degenerate Killing form over an algebraically
closed field `K` of characteristic zero and a Cartan subalgebra `H` with root system
`RS := LieAlgebra.IsKilling.rootSystem H` and Weyl group `W := RS.weylGroup`, this module sets up:

1. **Left Weyl action on `SymmetricAlgebra K H`**: `weylCorootRep H`, `weylAct H`, the double-dual
   intertwining isomorphism `symEvalEquiv H : S(H) ≃ₐ[K] S(H**)`, `weylHilbertIdeal H`, and
   `weylCoinvariant H := S(H) ⧸ weylHilbertIdeal H`.
2. **Pseudoreflection classification and inertia**: every pseudoreflection of `RS.weylGroupRootRep`
   is a root reflection `ofIdx RS α` for a unique positive root `α`, every reflecting hyperplane
   `ker (coroot' α)` has inertia group `{1, ofIdx RS α}` of order `2`, and the number of
   pseudoreflections equals `|Φ⁺|`.
3. **Weyl discriminant**: `weylDiscriminant b = ∏_{α > 0} ι (coroot α)` is nonzero, homogeneous of
   degree `|Φ⁺|`, and transforms under `weylAct H w` by `weylSign RS b w`.
-/

public section

open LieAlgebra Module SymmetricAlgebra TauCeti TauCeti.SymmetricAlgebra

namespace LieModule

variable {K : Type} {L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-! ### 1. Left Weyl Action and Double-Dual Intertwining -/

section WeylAction

/-- The Weyl group `(IsKilling.rootSystem H).weylGroup` is finite. -/
private theorem finite_weylGroup (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    Finite (IsKilling.rootSystem H).weylGroup :=
  Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective

/-- The left representation of `W := (IsKilling.rootSystem H).weylGroup` on `H`, characterized by
`lam (weylCorootRep H w h) = (w⁻¹ • lam) h`. -/
noncomputable def weylCorootRep (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    Representation K (IsKilling.rootSystem H).weylGroup H where
  toFun w := (IsKilling.rootSystem H).weylGroupCorootRep
    ⟨MulOpposite.op ((w⁻¹ : (IsKilling.rootSystem H).weylGroup) :
      (IsKilling.rootSystem H).Aut), w⁻¹.2⟩
  map_one' := by
    have h1 : (⟨MulOpposite.op (((1 : (IsKilling.rootSystem H).weylGroup)⁻¹ :
          (IsKilling.rootSystem H).weylGroup) : (IsKilling.rootSystem H).Aut),
          (1 : (IsKilling.rootSystem H).weylGroup)⁻¹.2⟩ :
        (IsKilling.rootSystem H).weylGroup.op) = 1 :=
      Subtype.ext (by simp)
    rw [h1, map_one]
  map_mul' u v := by
    have hop : (⟨MulOpposite.op (((u * v)⁻¹ : (IsKilling.rootSystem H).weylGroup) :
          (IsKilling.rootSystem H).Aut), (u * v)⁻¹.2⟩ :
        (IsKilling.rootSystem H).weylGroup.op) =
      ⟨MulOpposite.op ((u⁻¹ : (IsKilling.rootSystem H).weylGroup) :
          (IsKilling.rootSystem H).Aut), u⁻¹.2⟩ *
      ⟨MulOpposite.op ((v⁻¹ : (IsKilling.rootSystem H).weylGroup) :
          (IsKilling.rootSystem H).Aut), v⁻¹.2⟩ :=
      Subtype.ext (by
        change MulOpposite.op (((u * v)⁻¹ : (IsKilling.rootSystem H).weylGroup) :
            (IsKilling.rootSystem H).Aut) =
          MulOpposite.op ((u⁻¹ : (IsKilling.rootSystem H).weylGroup) :
            (IsKilling.rootSystem H).Aut) *
          MulOpposite.op ((v⁻¹ : (IsKilling.rootSystem H).weylGroup) :
            (IsKilling.rootSystem H).Aut)
        rw [← MulOpposite.op_mul, mul_inv_rev, Subgroup.coe_mul])
    rw [hop, map_mul]

/-- The defining pairing identity `lam (weylCorootRep H w h) = (w⁻¹ • lam) h`. -/
@[simp]
theorem apply_weylCorootRep (w : (IsKilling.rootSystem H).weylGroup) (lam : Dual K H) (h : H) :
    lam (weylCorootRep H w h) = (w⁻¹ • lam) h := by
  symm
  exact RootPairing.Equiv.toLinearMap_weightEquiv
    ((w⁻¹ : (IsKilling.rootSystem H).weylGroup) : (IsKilling.rootSystem H).Aut) lam h

/-- `Module.evalEquiv K H` intertwines `weylCorootRep H` with `weylGroupRootRep.dual`. -/
theorem evalEquiv_weylCorootRep (w : (IsKilling.rootSystem H).weylGroup) (h : H) :
    Module.evalEquiv K H (weylCorootRep H w h) =
      (IsKilling.rootSystem H).weylGroupRootRep.dual w (Module.evalEquiv K H h) := by
  ext lam
  change lam (weylCorootRep H w h) = (w⁻¹ • lam) h
  exact apply_weylCorootRep w lam h

/-- `weylCorootRep H` at a reflection `ofIdx α` is `coreflection α`. -/
@[simp]
theorem weylCorootRep_ofIdx (α : H.root) (h : H) :
    weylCorootRep H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) h =
      (IsKilling.rootSystem H).coreflection α h := by
  apply sub_eq_zero.mp
  rw [← Module.forall_dual_apply_eq_zero_iff K]
  intro lam
  rw [map_sub, sub_eq_zero, apply_weylCorootRep,
    show (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α)⁻¹ =
      RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α from
      inv_eq_of_mul_eq_one_right (RootPairing.weylGroup.ofIdx_mul_self _ α),
    RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply, RootPairing.coreflection_apply]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    RootPairing.coroot', RootPairing.root']
  change lam h - lam ((IsKilling.rootSystem H).coroot α) * ((IsKilling.rootSystem H).root α) h =
    lam h - ((IsKilling.rootSystem H).root α) h * lam ((IsKilling.rootSystem H).coroot α)
  ring

/-- Every root reflection `ofIdx RS α` is distinct from `1`. -/
theorem weylGroup_ofIdx_ne_one (α : H.root) :
    RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α ≠ 1 := by
  intro h
  have h1 := congrArg (fun w : (IsKilling.rootSystem H).weylGroup ↦
    w • (IsKilling.rootSystem H).root α) h
  simp only [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
    RootPairing.reflection_apply_self, one_smul] at h1
  have h2 : (2 : K) • (IsKilling.rootSystem H).root α = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1.symm
  exact (IsKilling.rootSystem H).ne_zero α ((smul_eq_zero.mp h2).resolve_left two_ne_zero)

/-- The left Weyl group action on `SymmetricAlgebra K H` as `K`-algebra automorphisms. -/
noncomputable def weylAct (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (w : (IsKilling.rootSystem H).weylGroup) :
    SymmetricAlgebra K H ≃ₐ[K] SymmetricAlgebra K H :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.map K (weylCorootRep H w))
    (SymmetricAlgebra.map K (weylCorootRep H w⁻¹))
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ by
      simp [← mul_apply_eq_comp, ← map_mul])
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ by
      simp [← mul_apply_eq_comp, ← map_mul])

theorem weylAct_def (w : (IsKilling.rootSystem H).weylGroup) (p : SymmetricAlgebra K H) :
    weylAct H w p = SymmetricAlgebra.map K (weylCorootRep H w) p :=
  (rfl)

theorem weylAct_eq_symmetricAlgebra (w : (IsKilling.rootSystem H).weylGroup)
    (p : SymmetricAlgebra K H) :
    weylAct H w p = (weylCorootRep H).symmetricAlgebra w p := by
  rw [Representation.symmetricAlgebra_apply]
  rfl

@[simp]
theorem weylAct_ι (w : (IsKilling.rootSystem H).weylGroup) (h : H) :
    weylAct H w (ι K H h) = ι K H (weylCorootRep H w h) := by
  change SymmetricAlgebra.map K (weylCorootRep H w) (ι K H h) = _
  simp

@[simp]
theorem weylAct_one (p : SymmetricAlgebra K H) : weylAct H 1 p = p := by
  rw [weylAct_eq_symmetricAlgebra, map_one]; rfl

theorem weylAct_mul (u v : (IsKilling.rootSystem H).weylGroup) (p : SymmetricAlgebra K H) :
    weylAct H (u * v) p = weylAct H u (weylAct H v p) := by
  rw [weylAct_eq_symmetricAlgebra, weylAct_eq_symmetricAlgebra, weylAct_eq_symmetricAlgebra,
    map_mul]; rfl

@[simp]
theorem weylAct_symm (w : (IsKilling.rootSystem H).weylGroup) :
    (weylAct H w).symm = weylAct H w⁻¹ := by
  apply AlgEquiv.ext; intro p; rfl

/-- Evaluating `weylAct H w p` at `lam` is evaluating `p` at `w⁻¹ • lam`. -/
@[simp]
theorem lift_weylAct (w : (IsKilling.rootSystem H).weylGroup) (lam : Dual K H)
    (p : SymmetricAlgebra K H) :
    SymmetricAlgebra.lift lam (weylAct H w p) = SymmetricAlgebra.lift (w⁻¹ • lam) p := by
  change (SymmetricAlgebra.lift lam).comp (SymmetricAlgebra.map K (weylCorootRep H w)) p = _
  congr 1
  refine SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ ?_
  simp

/-- The invariants of `weylCorootRep H` coincide with `TauCeti.linearInvariants H`. -/
theorem symmetricAlgebraInvariants_weylCorootRep_eq :
    (weylCorootRep H).symmetricAlgebraInvariants = linearInvariants H := by
  ext p
  rw [Representation.mem_symmetricAlgebraInvariants, mem_linearInvariants_iff]
  constructor
  · intro hp w lam
    have h := congrArg (SymmetricAlgebra.lift lam) (hp w⁻¹)
    simpa only [← weylAct_eq_symmetricAlgebra, lift_weylAct, inv_inv] using h
  · intro hp w
    exact eq_of_forall_lift_apply_eq fun lam ↦ by
      rw [← weylAct_eq_symmetricAlgebra, lift_weylAct, hp w⁻¹ lam]

/-- An element of `linearInvariants H` is fixed by `weylAct H w`. -/
@[simp]
theorem weylAct_of_mem_linearInvariants {p : SymmetricAlgebra K H} (hp : p ∈ linearInvariants H)
    (w : (IsKilling.rootSystem H).weylGroup) :
    weylAct H w p = p := by
  rw [← symmetricAlgebraInvariants_weylCorootRep_eq,
    Representation.mem_symmetricAlgebraInvariants] at hp
  rw [weylAct_eq_symmetricAlgebra]
  exact hp w

/-- The canonical double-dual algebra isomorphism `S(H) ≃ₐ[K] S(H**)`. -/
noncomputable def symEvalEquiv (H : LieSubalgebra K L) :
    SymmetricAlgebra K H ≃ₐ[K] SymmetricAlgebra K (Dual K (Dual K H)) :=
  AlgEquiv.ofAlgHom
    (SymmetricAlgebra.map K (Module.evalEquiv K H).toLinearMap)
    (SymmetricAlgebra.map K (Module.evalEquiv K H).symm.toLinearMap)
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ by
      change SymmetricAlgebra.map K (Module.evalEquiv K H).toLinearMap
        (SymmetricAlgebra.map K (Module.evalEquiv K H).symm.toLinearMap
          (ι K (Dual K (Dual K H)) h)) = ι K (Dual K (Dual K H)) h
      simp only [map_apply_ι, LinearEquiv.coe_coe]
      exact congrArg (ι K (Dual K (Dual K H))) ((Module.evalEquiv K H).apply_symm_apply h))
    (SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ by
      change SymmetricAlgebra.map K (Module.evalEquiv K H).symm.toLinearMap
        (SymmetricAlgebra.map K (Module.evalEquiv K H).toLinearMap (ι K H h)) = ι K H h
      simp only [map_apply_ι, LinearEquiv.coe_coe]
      exact congrArg (ι K H) ((Module.evalEquiv K H).symm_apply_apply h))

omit [CharZero K] [IsAlgClosed K] [LieAlgebra.IsKilling K L] [H.IsCartanSubalgebra] in
theorem symEvalEquiv_symm_def (q : SymmetricAlgebra K (Dual K (Dual K H))) :
    (symEvalEquiv H).symm q =
      SymmetricAlgebra.map K (Module.evalEquiv K H).symm.toLinearMap q :=
  (rfl)

omit [CharZero K] [IsAlgClosed K] [LieAlgebra.IsKilling K L] [H.IsCartanSubalgebra] in
@[simp]
theorem symEvalEquiv_ι (h : H) :
    symEvalEquiv H (ι K H h) = ι K (Dual K (Dual K H)) (Module.evalEquiv K H h) := by
  change SymmetricAlgebra.map K (Module.evalEquiv K H).toLinearMap (ι K H h) = _
  simp

/-- `symEvalEquiv H` intertwines `weylAct H w` with `weylGroupRootRep.dual.symmetricAlgebra w`. -/
theorem symEvalEquiv_weylAct (w : (IsKilling.rootSystem H).weylGroup)
    (p : SymmetricAlgebra K H) :
    symEvalEquiv H (weylAct H w p) =
      (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebra w (symEvalEquiv H p) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgEquiv.commutes, AlgEquiv.commutes, Representation.symmetricAlgebra_apply,
      AlgHom.commutes]
  | ι h =>
    rw [weylAct_ι, symEvalEquiv_ι, symEvalEquiv_ι, Representation.symmetricAlgebra_apply,
      map_apply_ι, evalEquiv_weylCorootRep]
  | mul p q hp hq =>
    rw [map_mul, map_mul, map_mul, Representation.symmetricAlgebra_apply, map_mul,
      ← Representation.symmetricAlgebra_apply, ← Representation.symmetricAlgebra_apply, hp, hq]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, map_add, hp, hq]

omit [CharZero K] [IsAlgClosed K] [LieAlgebra.IsKilling K L] [H.IsCartanSubalgebra] in
/-- `symEvalEquiv H` preserves the constant-term projection `algebraMapInv`. -/
@[simp]
theorem algebraMapInv_symEvalEquiv (p : SymmetricAlgebra K H) :
    SymmetricAlgebra.algebraMapInv (symEvalEquiv H p) = SymmetricAlgebra.algebraMapInv p := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι h => rw [symEvalEquiv_ι, algebraMapInv_ι, algebraMapInv_ι]
  | mul p q hp hq => simp [map_mul, hp, hq]
  | add p q hp hq => simp [map_add, hp, hq]

/-- `symEvalEquiv H` carries `linearInvariants H` onto the dual-representation invariants. -/
theorem map_symEvalEquiv_linearInvariants :
    (linearInvariants H).map (symEvalEquiv H).toAlgHom =
      (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraInvariants := by
  ext q
  simp only [Subalgebra.mem_map, Representation.mem_symmetricAlgebraInvariants]
  constructor
  · rintro ⟨p, hp, rfl⟩ w
    change (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebra w (symEvalEquiv H p) =
      symEvalEquiv H p
    rw [← symEvalEquiv_weylAct, weylAct_of_mem_linearInvariants hp w]
  · intro hq
    refine ⟨(symEvalEquiv H).symm q, ?_, (symEvalEquiv H).apply_symm_apply q⟩
    rw [← symmetricAlgebraInvariants_weylCorootRep_eq,
      Representation.mem_symmetricAlgebraInvariants]
    intro w
    apply (symEvalEquiv H).injective
    rw [← weylAct_eq_symmetricAlgebra, symEvalEquiv_weylAct,
      (symEvalEquiv H).apply_symm_apply, hq w]

/-- The algebra isomorphism `linearInvariants H ≃ₐ[K] ρ.dual.symmetricAlgebraInvariants` induced
by `symEvalEquiv H`. -/
noncomputable def linearInvariantsEvalEquiv (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    linearInvariants H ≃ₐ[K]
      (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraInvariants :=
  (AlgEquiv.subalgebraMap (symEvalEquiv H) (linearInvariants H)).trans
    (Subalgebra.equivOfEq _ _ (map_symEvalEquiv_linearInvariants (H := H)))

@[simp]
theorem coe_linearInvariantsEvalEquiv (a : linearInvariants H) :
    (linearInvariantsEvalEquiv H a : SymmetricAlgebra K (Dual K (Dual K H))) =
      symEvalEquiv H (a : SymmetricAlgebra K H) := by
  simp [linearInvariantsEvalEquiv]

/-- The Hilbert ideal `RW₊ · R` of the Weyl group action on `R = S(H)`. -/
noncomputable def weylHilbertIdeal (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    Ideal (SymmetricAlgebra K H) :=
  (weylCorootRep H).symmetricAlgebraHilbertIdeal

/-- The coinvariant algebra `C = S(H) ⧸ RW₊ · S(H)` of the Weyl group. -/
abbrev weylCoinvariant (H : LieSubalgebra K L) [H.IsCartanSubalgebra] : Type _ :=
  SymmetricAlgebra K H ⧸ weylHilbertIdeal H

/-- `symEvalEquiv H` carries `weylHilbertIdeal H` onto the dual-representation Hilbert ideal. -/
theorem map_symEvalEquiv_weylHilbertIdeal :
    (weylHilbertIdeal H).map (symEvalEquiv H).toAlgHom.toRingHom =
      (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal := by
  let ρ := (IsKilling.rootSystem H).weylGroupRootRep.dual
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, weylHilbertIdeal,
      Representation.symmetricAlgebraHilbertIdeal_le_iff]
    intro p hp hpirr
    change symEvalEquiv H p ∈ ρ.symmetricAlgebraHilbertIdeal
    refine ρ.mem_symmetricAlgebraHilbertIdeal_of_mem ?_ ?_
    · rw [← map_symEvalEquiv_linearInvariants]
      exact ⟨p, symmetricAlgebraInvariants_weylCorootRep_eq (H := H) ▸ hp, rfl⟩
    · rw [mem_irrelevant_iff_algebraMapInv_eq_zero] at hpirr ⊢
      rwa [algebraMapInv_symEvalEquiv]
  · rw [Representation.symmetricAlgebraHilbertIdeal_le_iff]
    intro q hq hqirr
    rw [← map_symEvalEquiv_linearInvariants] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    refine Ideal.mem_map_of_mem _ ?_
    refine (weylCorootRep H).mem_symmetricAlgebraHilbertIdeal_of_mem
      (symmetricAlgebraInvariants_weylCorootRep_eq (H := H) ▸ hp) ?_
    rw [mem_irrelevant_iff_algebraMapInv_eq_zero] at hqirr ⊢
    simpa [algebraMapInv_symEvalEquiv] using hqirr

theorem weylHilbertIdeal_def :
    weylHilbertIdeal H = (weylCorootRep H).symmetricAlgebraHilbertIdeal :=
  (rfl)

/-- `symEvalEquiv H` descends to a `K`-algebra isomorphism on coinvariant algebras. -/
noncomputable def weylCoinvariantEvalEquiv (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    weylCoinvariant H ≃ₐ[K]
      SymmetricAlgebra K (Dual K (Dual K H)) ⧸
        (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal :=
  Ideal.quotientEquivAlg (weylHilbertIdeal H)
    (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal
    (symEvalEquiv H) (map_symEvalEquiv_weylHilbertIdeal (H := H)).symm

@[simp]
theorem weylCoinvariantEvalEquiv_mk (p : SymmetricAlgebra K H) :
    weylCoinvariantEvalEquiv H (Ideal.Quotient.mk (weylHilbertIdeal H) p) =
      Ideal.Quotient.mk
        (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraHilbertIdeal
        (symEvalEquiv H p) :=
  (rfl)

end WeylAction

/-! ### 2. Pseudoreflection Classification and Reflecting Hyperplanes -/

section Pseudoreflections

/-- `RS.weylGroupRootRep` is faithful. -/
theorem weylGroupRootRep_injective :
    Function.Injective (IsKilling.rootSystem H).weylGroupRootRep := by
  intro u v huv
  apply RootPairing.weylGroup.ext
  intro lam
  exact LinearMap.congr_fun huv lam

/-- `RS.coroot' α (RS.root α) = 2`. -/
theorem coroot'_apply_root_self (α : H.root) :
    (IsKilling.rootSystem H).coroot' α ((IsKilling.rootSystem H).root α) = 2 := by
  change (IsKilling.rootSystem H).pairing α α = 2
  exact (IsKilling.rootSystem H).pairing_same α

/-- Every coroot of `IsKilling.rootSystem H` is nonzero. -/
theorem coroot_ne_zero (α : H.root) :
    (IsKilling.rootSystem H).coroot α ≠ 0 := by
  have h := (IsKilling.rootSystem H).flip.ne_zero α
  simp

/-- Every reflection `ofIdx α` fixes the hyperplane `ker (coroot' α)` of codimension 1. -/
theorem fixedSubmodule_weylGroupRootRep_ofIdx (α : H.root) :
    ((IsKilling.rootSystem H).weylGroupRootRep
      (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α)).fixedSubmodule =
      LinearMap.ker ((IsKilling.rootSystem H).coroot' α) := by
  ext lam
  rw [LinearMap.mem_fixedSubmodule_iff, LinearMap.mem_ker]
  change (IsKilling.rootSystem H).reflection α lam = lam ↔ _
  rw [RootPairing.reflection_apply, sub_eq_self, smul_eq_zero]
  simp

/-- Every root reflection is a pseudoreflection of `RS.weylGroupRootRep`. -/
theorem finrank_quotient_fixedSubmodule_ofIdx (α : H.root) :
    Module.finrank K
      (Dual K H ⧸ ((IsKilling.rootSystem H).weylGroupRootRep
        (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α)).fixedSubmodule) = 1 := by
  rw [fixedSubmodule_weylGroupRootRep_ofIdx]
  have hne : (IsKilling.rootSystem H).coroot' α ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun f : Dual K (Dual K H) ↦ f ((IsKilling.rootSystem H).root α)) h
    rw [coroot'_apply_root_self, LinearMap.zero_apply] at h2
    exact two_ne_zero h2
  have hsurj := ((IsKilling.rootSystem H).coroot' α).surjective_or_eq_zero.resolve_right hne
  exact (LinearMap.quotKerEquivOfSurjective _ hsurj).finrank_eq.trans (Module.finrank_self K)

/-- `RS.weylGroupRootRep` is generated by pseudoreflections. -/
theorem pseudoreflectionSubgroup_weylGroupRootRep_eq_top :
    (IsKilling.rootSystem H).weylGroupRootRep.pseudoreflectionSubgroup = ⊤ := by
  rw [eq_top_iff]
  intro g _
  obtain ⟨w, hw⟩ := g
  induction hw using RootPairing.weylGroup.induction with
  | mem α =>
    exact Representation.mem_pseudoreflectionSubgroup_of_finrank_quotient_eq_one
      (IsKilling.rootSystem H).weylGroupRootRep
      (finrank_quotient_fixedSubmodule_ofIdx (H := H) α)
  | one => exact one_mem _
  | mul w₁ w₂ hw₁ hw₂ ih₁ ih₂ =>
    change (⟨w₁, hw₁⟩ : (IsKilling.rootSystem H).weylGroup) * ⟨w₂, hw₂⟩ ∈
      (IsKilling.rootSystem H).weylGroupRootRep.pseudoreflectionSubgroup
    exact mul_mem (ih₁ trivial) (ih₂ trivial)

omit [CharZero K] [IsAlgClosed K] in
private lemma finrank_quotient_top_zero (V : Type*) [AddCommGroup V] [Module K V] :
    Module.finrank K (V ⧸ (⊤ : Submodule K V)) = 0 := by
  have _ : Subsingleton (V ⧸ (⊤ : Submodule K V)) :=
    Submodule.Quotient.subsingleton_iff.mpr rfl
  exact Module.finrank_zero_of_subsingleton

/-- Any pseudoreflection `w ∈ W` has a unique `(-1)`-eigenline orthogonal to its fixed hyperplane
`F` under `invForm`; hence `w * w = 1`, `w` is completely determined by `F`, and if `w` negates a
root `α` (or fixes `ker (coroot' α)`) then `w = ofIdx α`. -/
private lemma pseudoreflection_structure
    {w : (IsKilling.rootSystem H).weylGroup}
    (hw : Module.finrank K
      (Dual K H ⧸ ((IsKilling.rootSystem H).weylGroupRootRep w).fixedSubmodule) = 1) :
    w * w = 1 ∧
    (∀ α : H.root,
      (w • (IsKilling.rootSystem H).root α = -(IsKilling.rootSystem H).root α ∨
        ((IsKilling.rootSystem H).weylGroupRootRep w).fixedSubmodule =
          LinearMap.ker ((IsKilling.rootSystem H).coroot' α)) →
      w = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) := by
  have _ : Finite (IsKilling.rootSystem H).weylGroup := finite_weylGroup H
  let RS := IsKilling.rootSystem H
  let F := (RS.weylGroupRootRep w).fixedSubmodule
  let B := TauCeti.invForm (K := K) (H := H)
  have hsymm : B.IsSymm := TauCeti.invForm_isSymm (H := H)
  have hnd : B.Nondegenerate := TauCeti.invForm_nondegenerate (H := H)
  have hwinv (x y : Dual K H) : B (w • x) (w • y) = B x y := by
    rw [TauCeti.invForm_weylGroup_smul_left, inv_smul_smul]
  let Φ : Dual K H →ₗ[K] Dual K F :=
    { toFun x := (B x).comp F.subtype
      map_add' x y := by ext ⟨u, hu⟩; simp
      map_smul' r x := by ext ⟨u, hu⟩; simp }
  have hΦker : LinearMap.ker Φ = B.orthogonal F := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.BilinForm.mem_orthogonal_iff, Φ,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.ext_iff, LinearMap.comp_apply,
      Submodule.coe_subtype, LinearMap.zero_apply, Subtype.forall]
    exact forall₂_congr fun u _ ↦ ⟨fun h ↦ (hsymm.eq u x).trans h, fun h ↦ (hsymm.eq x u).trans h⟩
  have hFdim : Module.finrank K F + 1 = Module.finrank K (Dual K H) := by
    have hq := Submodule.finrank_quotient_add_finrank F
    rw [hw] at hq
    omega
  have hΦsurj : Function.Surjective Φ := by
    have hBinj : Function.Injective B := fun x y h ↦ sub_eq_zero.mp <| hnd.1 _ fun z ↦ by
      have hz := LinearMap.congr_fun h z
      rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
      exact hz
    have hBsurj : Function.Surjective B :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (Subspace.dual_finrank_eq (K := K) (V := Dual K H)).symm).mp hBinj
    obtain ⟨F', hF'⟩ := exists_isCompl F
    let proj : Dual K H →ₗ[K] F := F.projectionOnto F' hF'
    intro φ
    obtain ⟨x, hx⟩ := hBsurj (φ.comp proj)
    refine ⟨x, LinearMap.ext fun u ↦ ?_⟩
    have h1 := LinearMap.congr_fun hx u.1
    have hproj : proj u.1 = u := Submodule.projectionOnto_apply_left hF' u
    simpa [Φ, hproj] using h1
  have horth_dim : Module.finrank K (B.orthogonal F) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hΦsurj, finrank_top, Subspace.dual_finrank_eq, hΦker] at hrn
    omega
  obtain ⟨v, hv_orth, hv0⟩ : ∃ v ∈ B.orthogonal F, v ≠ 0 :=
    Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by
      rw [hbot, finrank_bot] at horth_dim; exact Nat.zero_ne_one horth_dim
  have horth_span : B.orthogonal F = K ∙ v :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv_orth))
      (by rw [finrank_span_singleton hv0, horth_dim])).symm
  have hwv_mem : w • v ∈ B.orthogonal F := by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro u hu
    have hu' : w • u = u := LinearMap.mem_fixedSubmodule_iff.mp hu
    have hwu : w⁻¹ • u = u := by rw [← hu', inv_smul_smul]; exact hu'.symm
    have h1 : B u (w • v) = B (w⁻¹ • u) v := by rw [← hwinv (w⁻¹ • u) v, smul_inv_smul]
    rw [h1, hwu]; exact hv_orth u hu
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (horth_span ▸ hwv_mem)
  have hv_notMem : v ∉ F := by
    intro hvF
    have hnil (x : Dual K H) : w • (w • x - x) = w • x - x := by
      have hmem : w • x - x ∈ B.orthogonal F := by
        rw [LinearMap.BilinForm.mem_orthogonal_iff]
        intro u hu
        rw [map_sub, sub_eq_zero]
        have hu' : w • u = u := LinearMap.mem_fixedSubmodule_iff.mp hu
        conv_lhs => rw [← hu']
        exact hwinv u x
      exact LinearMap.mem_fixedSubmodule_iff.mp
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvF) (horth_span ▸ hmem))
    have hpow : ∀ n : ℕ, ∀ x : Dual K H, (w ^ n) • x = x + (n : K) • (w • x - x) := by
      intro n
      induction n with
      | zero => intro x; simp
      | succ n ih =>
        intro x
        rw [pow_succ', mul_smul, ih, smul_add, smul_comm, hnil x,
          Nat.cast_add, Nat.cast_one, add_smul, one_smul]
        abel
    obtain ⟨m, hmpos, hm⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite w)
    have hw1 : w = 1 := RootPairing.weylGroup.ext fun x ↦ by
      have hmx := hpow m x
      rw [hm, one_smul] at hmx
      have hz : (m : K) • (w • x - x) = 0 := by
        have := congrArg (· - x) hmx.symm; simpa using this
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hmpos.ne'))
    have htop : F = ⊤ := by ext x; simp [F, hw1, LinearMap.mem_fixedSubmodule_iff]
    have h0 : Module.finrank K (Dual K H ⧸ F) = 0 := by
      rw [htop]; exact finrank_quotient_top_zero (Dual K H)
    have hw' : Module.finrank K (Dual K H ⧸ F) = 1 := hw
    omega
  have hsup : F ⊔ (K ∙ v) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    have hdisj : F ⊓ (K ∙ v) = ⊥ := by
      rw [eq_bot_iff]
      rintro x ⟨hxF, hxv⟩
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxv
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · exfalso; exact hv_notMem (by have := F.smul_mem a⁻¹ hxF; rwa [inv_smul_smul₀ ha] at this)
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq F (K ∙ v)
    rw [hdisj, finrank_bot, add_zero, finrank_span_singleton hv0] at hadd
    omega
  have hBvv : B v v ≠ 0 := fun h0 ↦ hv0 <| hnd.1 v fun x ↦ by
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top (x := x))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [map_add, map_smul, hsymm.eq v u, hv_orth u hu, h0, smul_zero, add_zero]
  have hc_neg : c = -1 := by
    have hsq : c * c * B v v = B v v := by
      have h := hwinv v v
      rw [← hc, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc] at h
      exact h
    have hc1 : c ≠ 1 := fun h1 ↦ hv_notMem (LinearMap.mem_fixedSubmodule_iff.mpr <| by
      change w • v = v; rw [← hc, h1, one_smul])
    exact (mul_self_eq_one_iff.mp (mul_right_cancel₀ hBvv (by rw [hsq, one_mul]))).resolve_left hc1
  have hwv_neg : w • v = -v := by rw [← hc, hc_neg, neg_one_smul]
  constructor
  · apply RootPairing.weylGroup.ext
    intro x
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top (x := x))
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hu' : w • u = u := LinearMap.mem_fixedSubmodule_iff.mp hu
    rw [mul_smul, smul_add, smul_add, hu', hu', smul_comm w a, hwv_neg, smul_neg, smul_neg,
      smul_comm w a, hwv_neg, smul_neg, neg_neg, one_smul]
  · intro α hcond
    have hroot_span : ∃ a : K, a ≠ 0 ∧ RS.root α = a • v := by
      rcases hcond with hneg | hFker
      · obtain ⟨u, hu, y, hy, hdec⟩ :=
          Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top (x := RS.root α))
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
        have hu' : w • u = u := LinearMap.mem_fixedSubmodule_iff.mp hu
        have hneg' : u + a • (-v) = -(u + a • v) := by
          have := hneg; rwa [← hdec, smul_add, hu', smul_comm w a, hwv_neg] at this
        have hu2 : (2 : K) • u = 0 := by
          rw [two_smul]
          have h1 := congrArg (· + (u + a • v)) hneg'
          simp only [neg_add_cancel] at h1
          have h2 : u + a • (-v) + (u + a • v) = u + u := by rw [smul_neg]; abel
          exact h2.symm.trans h1
        have hu0 : u = 0 := (smul_eq_zero.mp hu2).resolve_left two_ne_zero
        subst hu0; rw [zero_add] at hdec
        exact ⟨a, fun ha ↦ RS.ne_zero α (by rw [← hdec, ha, zero_smul]), hdec.symm⟩
      · have horth_α : RS.root α ∈ B.orthogonal F := by
          rw [LinearMap.BilinForm.mem_orthogonal_iff]
          intro u hu
          have hker0 : RS.coroot' α u = 0 := LinearMap.mem_ker.mp (hFker ▸ hu)
          have hker : u (IsKilling.coroot (α : H.root)) = 0 := hker0
          have hnorm := TauCeti.invForm_coroot_weight (H := H) u α
          rw [hker, zero_mul] at hnorm
          exact (mul_eq_zero.mp hnorm.symm).resolve_left two_ne_zero
        obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (horth_span ▸ horth_α)
        exact ⟨a, fun ha0 ↦ RS.ne_zero α (by rw [← ha, ha0, zero_smul]), ha.symm⟩
    obtain ⟨a, ha0, hroot_eq⟩ := hroot_span
    have hF_ker : F = LinearMap.ker (RS.coroot' α) := by
      refine Submodule.eq_of_le_of_finrank_eq (fun x hxF ↦ ?_) ?_
      · rw [LinearMap.mem_ker]
        have hBxα : invForm (H := H) x (Weight.toLinear K H L (α : H.root)) = 0 := by
          change B x (RS.root α) = 0
          rw [hroot_eq, map_smul, hv_orth x hxF, smul_zero]
        have hnorm := TauCeti.invForm_coroot_weight (H := H) x α
        rw [hBxα, mul_zero] at hnorm
        exact (mul_eq_zero.mp hnorm).resolve_right
          (TauCeti.invForm_self_ne_zero (H := H) (fun h0 ↦
            RS.ne_zero α (Weight.coe_toLinear_eq_zero_iff.mpr h0)))
      · have hkerdim := finrank_quotient_fixedSubmodule_ofIdx (H := H) α
        rw [fixedSubmodule_weylGroupRootRep_ofIdx] at hkerdim
        have hq := Submodule.finrank_quotient_add_finrank (LinearMap.ker (RS.coroot' α))
        rw [hkerdim] at hq
        omega
    apply RootPairing.weylGroup.ext
    intro x
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top (x := x))
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hu_ker : RS.coroot' α u = 0 := LinearMap.mem_ker.mp (hF_ker ▸ hu)
    have hu_w : w • u = u := LinearMap.mem_fixedSubmodule_iff.mp hu
    have hu_s : RootPairing.weylGroup.ofIdx RS α • u = u := by
      rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        RootPairing.reflection_apply, hu_ker, zero_smul, sub_zero]
    have hv_s : RootPairing.weylGroup.ofIdx RS α • v = -v := by
      have hroot_s : RootPairing.weylGroup.ofIdx RS α • RS.root α = -RS.root α := by
        rw [RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
          RootPairing.reflection_apply_self]
      rw [hroot_eq, smul_comm _ a, ← smul_neg] at hroot_s
      exact smul_right_injective (Dual K H) ha0 hroot_s
    rw [smul_add, smul_add, hu_w, hu_s, smul_comm w t, smul_comm _ t, hwv_neg, hv_s]

/-- **Classification of pseudoreflections in the Weyl group**: every pseudoreflection of
`RS.weylGroupRootRep` is a root reflection `ofIdx RS α` for some root `α`. -/
theorem exists_ofIdx_of_finrank_quotient_fixedSubmodule_eq_one
    (b : (IsKilling.rootSystem H).Base) {w : (IsKilling.rootSystem H).weylGroup}
    (hw : Module.finrank K
      (Dual K H ⧸ ((IsKilling.rootSystem H).weylGroupRootRep w).fixedSubmodule) = 1) :
    ∃ α : H.root, w = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α := by
  let RS := IsKilling.rootSystem H
  suffices ∀ n : ℕ, ∀ u : RS.weylGroup, (inversions RS b u).ncard ≤ n →
      Module.finrank K (Dual K H ⧸ (RS.weylGroupRootRep u).fixedSubmodule) = 1 →
      ∃ α : H.root, u = RootPairing.weylGroup.ofIdx RS α from
    this (inversions RS b w).ncard w le_rfl hw
  intro n
  induction n with
  | zero =>
    intro u hn hu
    have hempty : inversions RS b u = ∅ :=
      (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.le_zero.mp hn)
    have hu1 : u = 1 := by
      by_contra hne
      obtain ⟨i, _, hi⟩ := exists_mem_support_mem_inversions_of_ne_one RS b hne
      exact (Set.eq_empty_iff_forall_notMem.mp hempty i) hi
    subst hu1
    have htop : (RS.weylGroupRootRep 1).fixedSubmodule = ⊤ := by
      ext x; simp [LinearMap.mem_fixedSubmodule_iff]
    have h0 : Module.finrank K (Dual K H ⧸ (RS.weylGroupRootRep 1).fixedSubmodule) = 0 := by
      rw [htop]; exact finrank_quotient_top_zero (Dual K H)
    omega
  | succ n ih =>
    intro u hn hu
    obtain ⟨hu_sq, hu_char⟩ := pseudoreflection_structure hu
    have hu_inv : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu_sq
    have hu_ne : u ≠ 1 := fun h1 ↦ by
      subst h1
      have htop : (RS.weylGroupRootRep 1).fixedSubmodule = ⊤ := by
        ext x; simp [LinearMap.mem_fixedSubmodule_iff]
      have h0 : Module.finrank K (Dual K H ⧸ (RS.weylGroupRootRep 1).fixedSubmodule) = 0 := by
        rw [htop]; exact finrank_quotient_top_zero (Dual K H)
      omega
    obtain ⟨i, hi, hiu⟩ := exists_mem_support_mem_inversions_of_ne_one RS b hu_ne
    let s := RootPairing.weylGroup.ofIdx RS i
    have hs_sq : s * s = 1 := RootPairing.weylGroup.ofIdx_mul_self RS i
    have hs_inv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs_sq
    by_cases hneg : u • RS.root i = -RS.root i
    · exact ⟨i, hu_char i (Or.inl hneg)⟩
    · let u' := s * u * s
      have hu'_finrank : Module.finrank K
          (Dual K H ⧸ (RS.weylGroupRootRep u').fixedSubmodule) = 1 := by
        let e : Dual K H ≃ₗ[K] Dual K H :=
          LinearEquiv.ofLinearMap (RS.weylGroupRootRep s) (RS.weylGroupRootRep s)
            (LinearMap.ext fun x ↦ by change (s * s) • x = x; rw [hs_sq, one_smul])
            (LinearMap.ext fun x ↦ by change (s * s) • x = x; rw [hs_sq, one_smul])
        have hmap : (RS.weylGroupRootRep u).fixedSubmodule.map (e : Dual K H →ₗ[K] Dual K H) =
            (RS.weylGroupRootRep u').fixedSubmodule := by
          ext x
          simp only [Submodule.mem_map, LinearEquiv.coe_coe, LinearMap.mem_fixedSubmodule_iff]
          constructor
          · rintro ⟨y, hy, rfl⟩
            change (s * u * s) • (s • y) = s • y
            rw [mul_assoc, mul_smul, mul_smul, ← mul_smul s s, hs_sq, one_smul]
            exact congrArg (s • ·) hy
          · intro hx
            refine ⟨s • x, ?_, ?_⟩
            · change u • (s • x) = s • x
              have hx' : (s * u * s) • x = x := hx
              calc u • (s • x) = s • (s • (u • (s • x))) := by
                    rw [← mul_smul s s, hs_sq, one_smul]
                _ = s • ((s * u * s) • x) := by simp [mul_smul]
                _ = s • x := by rw [hx']
            · change s • (s • x) = x
              rw [← mul_smul s s, hs_sq, one_smul]
        exact (Submodule.Quotient.equiv _ _ e hmap).symm.finrank_eq.trans hu
      have hcount1 : (inversions RS b (u * s)).ncard + 1 = (inversions RS b u).ncard :=
        ncard_inversions_mul_ofIdx_of_mem RS u b hi hiu
      have hneg_ui : ¬ b.IsPos (RS.weylGroupToPerm u i) := ((mem_inversions RS b u i).mp hiu).2
      have hne_i : RS.weylGroupToPerm u i ≠ i := fun h ↦
        hneg_ui (by rw [h]; exact b.isPos_of_mem_support hi)
      have hne_neg_i : RS.weylGroupToPerm u i ≠ RS.reflectionPerm i i := fun heq ↦ hneg <| by
        rw [RS.weylGroup_apply_root u i, heq, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self]
      have hneg_sui : ¬ b.IsPos (RS.weylGroupToPerm (s * u) i) := by
        rw [RootPairing.weylGroupToPerm_ofIdx_mul_apply]
        rw [RootPairing.Base.isPos_reflectionPerm_iff (P := RS) (b := b) hi hne_i hne_neg_i]
        exact hneg_ui
      have hisu : i ∈ inversions RS b (s * u) :=
        (mem_inversions RS b (s * u) i).mpr ⟨b.isPos_of_mem_support hi, hneg_sui⟩
      have hcount2 : (inversions RS b (s * u * s)).ncard + 1 = (inversions RS b (s * u)).ncard :=
        ncard_inversions_mul_ofIdx_of_mem RS (s * u) b hi hisu
      have hinv_eq : (inversions RS b (s * u)).ncard = (inversions RS b (u * s)).ncard := by
        have hsu_inv : (u * s)⁻¹ = s * u := by rw [mul_inv_rev, hs_inv, hu_inv]
        rw [← hsu_inv, ncard_inversions_inv]
      obtain ⟨β, hβ⟩ := ih u' (by change (inversions RS b (s * u * s)).ncard ≤ n; omega) hu'_finrank
      refine ⟨RS.weylGroupToPerm s β, ?_⟩
      have hconj : s * u' * s = u := by
        calc s * (s * u * s) * s = (s * s) * u * (s * s) := by simp only [mul_assoc]
          _ = u := by rw [hs_sq, one_mul, mul_one]
      rw [← hconj, hβ]
      apply RootPairing.weylGroup.ext
      intro lam
      have hroot_sβ : RS.root (RS.weylGroupToPerm s β) = s • RS.root β :=
        (RS.weylGroup_apply_root s β).symm
      have hcoroot_sβ : RS.coroot' (RS.weylGroupToPerm s β) lam = RS.coroot' β (s • lam) := by
        change lam (RS.coroot (RS.weylGroupToPerm s β)) = (s • lam) (RS.coroot β)
        have hperm : RS.coroot (RS.weylGroupToPerm s β) = weylCorootRep H s (RS.coroot β) := by
          rw [RootPairing.weylGroupToPerm_ofIdx_apply, weylCorootRep_ofIdx]
          exact RS.flip.root_reflectionPerm i β
        rw [hperm, apply_weylCorootRep, hs_inv]
      have hs_smul_smul (x : Dual K H) : s • (s • x) = x := by rw [← mul_smul, hs_sq, one_smul]
      rw [mul_smul, mul_smul, RootPairing.weylGroup.ofIdx_smul RS β,
        RootPairing.weylGroup.ofIdx_smul RS (RS.weylGroupToPerm s β),
        RootPairing.Equiv.reflection_smul, RootPairing.Equiv.reflection_smul,
        RootPairing.reflection_apply, RootPairing.reflection_apply,
        smul_sub, hs_smul_smul, smul_comm s, ← hroot_sβ, hcoroot_sβ]

/-- For every root `α`, the pointwise stabilizer of `ker (coroot' α)` in `W` is `{1, ofIdx α}`
of cardinality `2`. -/
theorem card_inertia_coroot_eq_two (α : H.root) :
    let := (IsKilling.rootSystem H).weylGroupRootRep.dual.symmetricAlgebraMulSemiringAction
    Nat.card ((Ideal.span {ι K (Dual K (Dual K H)) ((IsKilling.rootSystem H).coroot' α)}).inertia
      (IsKilling.rootSystem H).weylGroup) = 2 := by
  classical
  have _ : Finite (IsKilling.rootSystem H).weylGroup := finite_weylGroup H
  let RS := IsKilling.rootSystem H
  let _ := RS.weylGroupRootRep.dual.symmetricAlgebraMulSemiringAction
  let I := (Ideal.span {ι K (Dual K (Dual K H)) (RS.coroot' α)}).inertia RS.weylGroup
  let s := RootPairing.weylGroup.ofIdx RS α
  have hmem (w : RS.weylGroup) : w ∈ I ↔ w = 1 ∨ w = s := by
    rw [Representation.mem_dual_inertia_span_singleton_ι_iff_le_fixedSubmodule]
    constructor
    · intro hle
      by_cases hw1 : w = 1
      · exact Or.inl hw1
      · right
        have hne : RS.coroot' α ≠ 0 := fun h ↦ by
          have h2 := congrArg (fun f : Dual K (Dual K H) ↦ f (RS.root α)) h
          rw [coroot'_apply_root_self, LinearMap.zero_apply] at h2
          exact two_ne_zero h2
        have hcoat := LinearMap.isCoatom_ker_of_surjective
          ((RS.coroot' α).surjective_or_eq_zero.resolve_right hne)
        have hlt : (RS.weylGroupRootRep w).fixedSubmodule ≠ ⊤ := fun htop ↦ hw1 <|
          RootPairing.weylGroup.ext fun lam ↦ by
            have : lam ∈ (RS.weylGroupRootRep w).fixedSubmodule := htop.symm ▸ Submodule.mem_top
            simpa [LinearMap.mem_fixedSubmodule_iff, RootPairing.weylGroupRootRep] using this
        have heq : (RS.weylGroupRootRep w).fixedSubmodule = LinearMap.ker (RS.coroot' α) :=
          (hcoat.le_iff.mp hle).resolve_left hlt
        have hfin : Module.finrank K (Dual K H ⧸ (RS.weylGroupRootRep w).fixedSubmodule) = 1 := by
          rw [heq, ← fixedSubmodule_weylGroupRootRep_ofIdx α]
          exact finrank_quotient_fixedSubmodule_ofIdx α
        exact (pseudoreflection_structure hfin).2 α (Or.inr heq)
    · rintro (rfl | rfl)
      · intro lam _; simp [LinearMap.mem_fixedSubmodule_iff]
      · rw [fixedSubmodule_weylGroupRootRep_ofIdx α]
  have hset : (I : Set RS.weylGroup) = {1, s} := by ext w; simp [SetLike.mem_coe, hmem]
  change Nat.card (I : Set RS.weylGroup) = 2
  rw [Nat.card_coe_set_eq, hset, Set.ncard_pair (weylGroup_ofIdx_ne_one α).symm]

/-- Positive roots biject onto the reflecting hyperplanes of `RS.weylGroupRootRep` via
`α ↦ ker (coroot' α)`. -/
theorem reflectingHyperplanes_weylGroupRootRep (b : (IsKilling.rootSystem H).Base) :
    let _ : Finite (IsKilling.rootSystem H).weylGroup :=
      Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective
    (IsKilling.rootSystem H).weylGroupRootRep.reflectingHyperplanes =
      (posRootsFinset (IsKilling.rootSystem H) b).image
        (fun α ↦ LinearMap.ker ((IsKilling.rootSystem H).coroot' α)) := by
  classical
  have _ : Finite (IsKilling.rootSystem H).weylGroup := finite_weylGroup H
  let RS := IsKilling.rootSystem H
  ext U
  rw [Representation.mem_reflectingHyperplanes, Finset.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨α, rfl⟩ := exists_ofIdx_of_finrank_quotient_fixedSubmodule_eq_one b hw
    rcases mem_posRoots_or_mem_negRoots RS b α with hpos | hneg
    · exact ⟨α, (mem_posRootsFinset RS b α).mpr hpos,
        (fixedSubmodule_weylGroupRootRep_ofIdx α).symm⟩
    · let β := RS.reflectionPerm α α
      have hβpos : β ∈ posRoots RS b :=
        (mem_posRoots RS b β).mpr ((isPos_reflectionPerm_self_iff_mem_negRoots RS b α).mpr hneg)
      refine ⟨β, (mem_posRootsFinset RS b β).mpr hβpos, ?_⟩
      rw [fixedSubmodule_weylGroupRootRep_ofIdx α]
      ext lam
      change lam (RS.coroot (RS.reflectionPerm α α)) = 0 ↔ lam (RS.coroot α) = 0
      have hflip := RS.flip.root_reflectionPerm α α
      change RS.coroot (RS.reflectionPerm α α) = RS.coreflection α (RS.coroot α) at hflip
      rw [hflip, RootPairing.coreflection_apply_self, map_neg, neg_eq_zero]
  · rintro ⟨α, _, rfl⟩
    exact ⟨RootPairing.weylGroup.ofIdx RS α, finrank_quotient_fixedSubmodule_ofIdx α,
      fixedSubmodule_weylGroupRootRep_ofIdx α⟩

/-- Distinct positive roots define distinct reflecting hyperplanes. -/
theorem ker_coroot'_injOn_posRoots (b : (IsKilling.rootSystem H).Base) :
    Set.InjOn (fun α : H.root ↦ LinearMap.ker ((IsKilling.rootSystem H).coroot' α))
      (posRootsFinset (IsKilling.rootSystem H) b : Set H.root) := by
  let RS := IsKilling.rootSystem H
  intro α hα β hβ heq
  have hαp : b.IsPos α := (mem_posRoots RS b α).mp ((mem_posRootsFinset RS b α).mp hα)
  have hβp : b.IsPos β := (mem_posRoots RS b β).mp ((mem_posRootsFinset RS b β).mp hβ)
  have hcor : ∀ lam : Dual K H, RS.coroot' α lam = 0 ↔ RS.coroot' β lam = 0 := fun lam ↦
    SetLike.ext_iff.mp heq lam
  obtain ⟨c, hc⟩ : ∃ c : K, RS.coroot' β = c • RS.coroot' α := by
    have hαne : RS.coroot' α ≠ 0 := fun h ↦ by
      have h2 := congrArg (fun f : Dual K (Dual K H) ↦ f (RS.root α)) h
      rw [coroot'_apply_root_self, LinearMap.zero_apply] at h2
      exact two_ne_zero h2
    obtain ⟨lam₀, hlam₀⟩ : ∃ lam₀, RS.coroot' α lam₀ ≠ 0 := by
      by_contra! h; exact hαne (LinearMap.ext h)
    refine ⟨RS.coroot' β lam₀ / RS.coroot' α lam₀, LinearMap.ext fun lam ↦ ?_⟩
    have hker : RS.coroot' α (lam - (RS.coroot' α lam / RS.coroot' α lam₀) • lam₀) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hlam₀, sub_self]
    have hkerβ := (hcor _).mp hker
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hkerβ
    rw [hkerβ, LinearMap.smul_apply, smul_eq_mul]; ring
  have hcor_eq : RS.coroot β = c • RS.coroot α := by
    apply sub_eq_zero.mp
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro lam
    rw [map_sub, map_smul, sub_eq_zero]
    exact LinearMap.congr_fun hc lam
  have hdep : ¬ LinearIndependent K ![RS.coroot α, RS.coroot β] := fun hli ↦ by
    have h0 := Fintype.linearIndependent_iff.mp hli ![c, -1] (by simp [Fin.sum_univ_two, hcor_eq])
    simpa using h0 1
  have hflip_eq := (RootPairing.IsReduced.linearIndependent_iff (P := RS.flip)).not.mp hdep
  push Not at hflip_eq
  by_cases hαβ : α = β
  · exact hαβ
  · exfalso
    have h2 : RS.coroot α = -RS.coroot β := hflip_eq hαβ
    have hβ_eq : β = RS.reflectionPerm α α := RS.coroot.injective <| by
      have hflip := RS.flip.root_reflectionPerm α α
      change RS.coroot (RS.reflectionPerm α α) = RS.coreflection α (RS.coroot α) at hflip
      rw [hflip, RootPairing.coreflection_apply_self]
      exact neg_eq_iff_eq_neg.mp h2.symm
    have hβneg : ¬ b.IsPos β := by
      rw [hβ_eq]
      exact fun hp ↦ (mem_negRoots RS b α).mp
        ((isPos_reflectionPerm_self_iff_mem_negRoots RS b α).mp hp) hαp
    exact hβneg hβp

/-- Distinct positive roots have non-proportional coroots. -/
theorem coroot_not_smul_of_ne_posRoots (b : (IsKilling.rootSystem H).Base)
    {α β : H.root} (hα : α ∈ posRootsFinset (IsKilling.rootSystem H) b)
    (hβ : β ∈ posRootsFinset (IsKilling.rootSystem H) b) (hne : α ≠ β) (c : K) :
    (IsKilling.rootSystem H).coroot β ≠ c • (IsKilling.rootSystem H).coroot α := by
  intro hEq
  apply hne
  apply ker_coroot'_injOn_posRoots b hα hβ
  have hc0 : c ≠ 0 := fun hc ↦ coroot_ne_zero β (by rw [hEq, hc, zero_smul])
  ext lam
  simp only [LinearMap.mem_ker]
  change lam ((IsKilling.rootSystem H).coroot α) = 0 ↔ lam ((IsKilling.rootSystem H).coroot β) = 0
  rw [hEq, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc0]

/-- The number of pseudoreflections of `RS.weylGroupRootRep` equals `|Φ⁺|`. -/
theorem card_pseudoreflections_weylGroupRootRep (b : (IsKilling.rootSystem H).Base) :
    let _ : Finite (IsKilling.rootSystem H).weylGroup :=
      Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective
    let _ : Fintype (IsKilling.rootSystem H).weylGroup :=
      Fintype.ofFinite (IsKilling.rootSystem H).weylGroup
    (Finset.univ.filter fun w : (IsKilling.rootSystem H).weylGroup ↦
      Module.finrank K (Dual K H ⧸ ((IsKilling.rootSystem H).weylGroupRootRep w).fixedSubmodule) =
        1).card = (posRootsFinset (IsKilling.rootSystem H) b).card := by
  classical
  have _ : Finite (IsKilling.rootSystem H).weylGroup := finite_weylGroup H
  let RS := IsKilling.rootSystem H
  let _ : Fintype RS.weylGroup := Fintype.ofFinite RS.weylGroup
  refine (Finset.card_bij (fun α _ ↦ RootPairing.weylGroup.ofIdx RS α) ?_ ?_ ?_).symm
  · intro α _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, finrank_quotient_fixedSubmodule_ofIdx α⟩
  · intro α hα β hβ heq
    apply ker_coroot'_injOn_posRoots b hα hβ
    dsimp only
    rw [← fixedSubmodule_weylGroupRootRep_ofIdx α, ← fixedSubmodule_weylGroupRootRep_ofIdx β, heq]
  · intro w hw
    obtain ⟨α, rfl⟩ :=
      exists_ofIdx_of_finrank_quotient_fixedSubmodule_eq_one b (Finset.mem_filter.mp hw).2
    rcases mem_posRoots_or_mem_negRoots RS b α with hpos | hneg
    · exact ⟨α, (mem_posRootsFinset RS b α).mpr hpos, rfl⟩
    · let β := RS.reflectionPerm α α
      have hβpos : β ∈ posRoots RS b :=
        (mem_posRoots RS b β).mpr ((isPos_reflectionPerm_self_iff_mem_negRoots RS b α).mpr hneg)
      refine ⟨β, (mem_posRootsFinset RS b β).mpr hβpos, RootPairing.weylGroup.ext fun lam ↦ ?_⟩
      simp only [β, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul,
        RootPairing.reflection_apply, RootPairing.root_reflectionPerm,
        RootPairing.coroot'_reflectionPerm_self, LinearMap.neg_apply, neg_smul]
      rw [coroot'_apply_root_self, two_smul, sub_add_cancel_left, smul_neg, neg_neg]

end Pseudoreflections

/-! ### 3. The Weyl Discriminant -/

section Discriminant

/-- The Weyl discriminant `Δ = ∏_{α > 0} ι (coroot α)` in `SymmetricAlgebra K H`. -/
noncomputable def weylDiscriminant (b : (IsKilling.rootSystem H).Base) :
    SymmetricAlgebra K H :=
  ∏ α ∈ posRootsFinset (IsKilling.rootSystem H) b,
    ι K H ((IsKilling.rootSystem H).coroot α)

theorem weylDiscriminant_def (b : (IsKilling.rootSystem H).Base) :
    weylDiscriminant b =
      ∏ α ∈ posRootsFinset (IsKilling.rootSystem H) b,
        ι K H ((IsKilling.rootSystem H).coroot α) :=
  (rfl)

/-- `weylDiscriminant b` is homogeneous of degree `|Φ⁺|`. -/
theorem weylDiscriminant_mem_homogeneousSubmodule (b : (IsKilling.rootSystem H).Base) :
    weylDiscriminant b ∈
      homogeneousSubmodule K H (posRootsFinset (IsKilling.rootSystem H) b).card := by
  rw [weylDiscriminant]
  simpa only [Finset.sum_const, smul_eq_mul, mul_one] using
    SetLike.prod_mem_graded (homogeneousSubmodule K H)
      (F := posRootsFinset (IsKilling.rootSystem H) b) (fun _ ↦ 1)
      (fun α ↦ ι K H ((IsKilling.rootSystem H).coroot α))
      (fun α _ ↦ ι_mem_homogeneousSubmodule K H _)

/-- `weylDiscriminant b` is nonzero. -/
theorem weylDiscriminant_ne_zero (b : (IsKilling.rootSystem H).Base) :
    weylDiscriminant b ≠ 0 := by
  rw [weylDiscriminant, Finset.prod_ne_zero_iff]
  intro α _
  exact (map_ne_zero_iff _ (ι_injective K H)).mpr (coroot_ne_zero α)

/-- A simple reflection negates `weylDiscriminant b`. -/
theorem weylAct_ofIdx_weylDiscriminant (b : (IsKilling.rootSystem H).Base)
    {i : H.root} (hi : i ∈ b.support) :
    weylAct H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i) (weylDiscriminant b) =
      -weylDiscriminant b := by
  classical
  let RS := IsKilling.rootSystem H
  let s := RootPairing.weylGroup.ofIdx RS i
  have hi_pos : i ∈ posRootsFinset RS b :=
    (mem_posRootsFinset RS b i).mpr ((mem_posRoots RS b i).mpr (b.isPos_of_mem_support hi))
  rw [weylDiscriminant, map_prod, ← Finset.mul_prod_erase _ _ hi_pos,
    ← Finset.mul_prod_erase _ _ hi_pos]
  have hfirst : weylAct H s (ι K H (RS.coroot i)) = -ι K H (RS.coroot i) := by
    rw [weylAct_ι, weylCorootRep_ofIdx, RootPairing.coreflection_apply_self, map_neg]
  have hrest : ∏ α ∈ (posRootsFinset RS b).erase i, weylAct H s (ι K H (RS.coroot α)) =
      ∏ α ∈ (posRootsFinset RS b).erase i, ι K H (RS.coroot α) := by
    have hbij := bijOn_reflectionPerm_posRoots_diff_singleton RS b hi
    refine Finset.prod_bij (fun α _ ↦ RS.reflectionPerm i α) ?_ ?_ ?_ ?_
    · intro α hα
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hα
      have hres := hbij.mapsTo ⟨(mem_posRootsFinset RS b α).mp hmem, hne⟩
      exact Finset.mem_erase.mpr ⟨hres.2, (mem_posRootsFinset RS b _).mpr hres.1⟩
    · intro α₁ _ α₂ _ h; exact (RS.reflectionPerm i).injective h
    · intro β hβ
      have ⟨hne, hmem⟩ := Finset.mem_erase.mp hβ
      obtain ⟨α, ⟨hαp, hαne⟩, hαeq⟩ := hbij.surjOn ⟨(mem_posRootsFinset RS b β).mp hmem, hne⟩
      exact ⟨α, Finset.mem_erase.mpr ⟨hαne, (mem_posRootsFinset RS b α).mpr hαp⟩, hαeq⟩
    · intro α _
      rw [weylAct_ι, weylCorootRep_ofIdx]
      congr 1
      have hflip := RS.flip.root_reflectionPerm i α
      exact hflip.symm
  rw [hfirst, hrest, neg_mul]

/-- Every Weyl group element acts on `weylDiscriminant b` by its sign `weylSign RS b w`. -/
theorem weylAct_weylDiscriminant (b : (IsKilling.rootSystem H).Base)
    (w : (IsKilling.rootSystem H).weylGroup) :
    weylAct H w (weylDiscriminant b) =
      (weylSign (IsKilling.rootSystem H) b w : ℤ) • weylDiscriminant b := by
  obtain ⟨l, rfl⟩ := exists_wordProd_eq (IsKilling.rootSystem H) b w
  induction l with
  | nil => rw [wordProd_nil, weylAct_one, map_one]; simp
  | cons i l ih =>
    rw [wordProd_cons, weylAct_mul, ih, map_zsmul, weylAct_ofIdx_weylDiscriminant b i.2,
      map_mul, weylSign_ofIdx]
    simp [smul_neg, neg_smul]

end Discriminant

end LieModule
