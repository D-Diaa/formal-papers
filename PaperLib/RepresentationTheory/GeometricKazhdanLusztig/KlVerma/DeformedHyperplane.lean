module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.DeformedVerma

import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral

/-!
# Formal, Generic, and Codimension-1 Hyperplane Deformed Verma Modules

Building on `LieModule.DeformedVerma`, this module develops the formal, generic, and
codimension-1 hyperplane fibers of deformed Verma modules for a finite-dimensional semisimple Lie
algebra `L` with non-degenerate Killing form over an algebraically closed field `K` of
characteristic zero, Cartan subalgebra `H`, base `b`, and basis `B : Fin r → H`:

1. **Formal deformed Verma modules** `LieModule.FormalVerma b B lam` over
   `Rhat := MvPowerSeries (Fin (Module.finrank K H)) K`, central character computation via
   `embedAt B (w • (lam + ρ)) (hcProjectionLinear b z)`, and degree-1 extraction `rhatDeg1`.
2. **Generic fiber** `LieModule.GenericVerma b B lam` over `Q := FractionRing Rhat`: pairwise
   distinct central characters (`deformedCentralCharacter_genericWeight_injective`), zero `Hom`
   between distinct generic Vermas (`genericVerma_hom_eq_zero_of_ne`), irreducibility
   (`isSimpleModule_genericVerma`), and `genericVermaPiEndEquiv : End (∏ w, M_Q(w · lam)) ≃ₐ[Q]
   (W → Q)`.
3. **Codimension-1 hyperplane localization** `LocalRingAtRoot B α` (`Rhat_α`) and residue field
   `HyperplaneField B α` (`L_α`): central character equality iff `v = u ∨ v = s_α * u`
   (`deformedCentralCharacter_hyperplaneWeight_eq_iff`), Casimir classification of singular
   vectors (`eq_smul_root_of_singular_hyperplaneVerma`), and irreducibility when `w⁻¹(α) < 0`
   (`isSimpleModule_hyperplaneVerma_of_isNeg`).
-/

public section

open LieAlgebra Module TauCeti TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace LieModule

universe v

variable {K : Type} {L : Type v} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

local notation "U" => _root_.UniversalEnvelopingAlgebra K L

/-! ### 1. Formal Deformed Verma Modules Over `Rhat` -/

section FormalDeformedVerma

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] in
/-- Characterization of `embedAt B x` as `toMvPowerSeries B ∘ translation x`. -/
theorem embedAt_eq_toMvPowerSeries_translation
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (x : Dual K H)
    (p : SymmetricAlgebra K H) :
    embedAt B x p = toMvPowerSeries B (SymmetricAlgebra.translation x p) := by
  change embedAt B x p = ((toMvPowerSeries B).comp (SymmetricAlgebra.translation x).toAlgHom) p
  congr 1
  refine SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ ?_
  change embedAt B x (SymmetricAlgebra.ι K H h) =
    toMvPowerSeries B (SymmetricAlgebra.translation x (SymmetricAlgebra.ι K H h))
  rw [embedAt_ι, SymmetricAlgebra.translation_ι, map_add, AlgHom.commutes,
    MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, add_comm]

/-- The formal deformed weight `h ↦ C (lam h) + toMvPowerSeries B (ι h)` over `Rhat`. -/
noncomputable def formalWeight (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) : H →ₗ[K] MvPowerSeries (Fin (Module.finrank K H)) K :=
  (embedAt B lam).toLinearMap.comp (SymmetricAlgebra.ι K H)

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] in
@[simp]
theorem formalWeight_apply (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) (h : H) :
    formalWeight B lam h =
      MvPowerSeries.C (lam h) + toMvPowerSeries B (SymmetricAlgebra.ι K H h) := by
  change embedAt B lam (SymmetricAlgebra.ι K H h) = _
  rw [embedAt_ι, add_comm]

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] in
theorem lift_formalWeight_eq_embedAt (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) : SymmetricAlgebra.lift (formalWeight B lam) = embedAt B lam :=
  SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ by
    change SymmetricAlgebra.lift (formalWeight B lam) (SymmetricAlgebra.ι K H h) =
      embedAt B lam (SymmetricAlgebra.ι K H h)
    rw [SymmetricAlgebra.lift_ι_apply]; rfl

/-- **The formal deformed Verma module** `M_Rhat(lam)` over `Rhat`. -/
abbrev FormalVerma (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (lam : Dual K H) :=
  DeformedVerma b (MvPowerSeries (Fin (Module.finrank K H)) K) (formalWeight B lam)

/-- Commutation of `weylAct H w` with `SymmetricAlgebra.translation`. -/
theorem weylAct_translation (w : (IsKilling.rootSystem H).weylGroup) (x : Dual K H)
    (p : SymmetricAlgebra K H) :
    weylAct H w (SymmetricAlgebra.translation x p) =
      SymmetricAlgebra.translation (w • x) (weylAct H w p) := by
  change ((weylAct H w).toAlgHom.comp (SymmetricAlgebra.translation x).toAlgHom) p =
    ((SymmetricAlgebra.translation (w • x)).toAlgHom.comp (weylAct H w).toAlgHom) p
  congr 1
  refine SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ ?_
  change weylAct H w (SymmetricAlgebra.translation x (SymmetricAlgebra.ι K H h)) =
    SymmetricAlgebra.translation (w • x) (weylAct H w (SymmetricAlgebra.ι K H h))
  rw [SymmetricAlgebra.translation_ι, map_add, AlgEquiv.commutes, weylAct_ι,
    SymmetricAlgebra.translation_ι]
  have h1 := lift_weylAct (H := H) w (w • x) (SymmetricAlgebra.ι K H h)
  rw [weylAct_ι, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, inv_smul_smul] at h1
  rw [h1]

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] in
private lemma translation_translation (x y : Dual K H) (p : SymmetricAlgebra K H) :
    SymmetricAlgebra.translation x (SymmetricAlgebra.translation y p) =
      SymmetricAlgebra.translation (x + y) p := by
  change ((SymmetricAlgebra.translation x).toAlgHom.comp
    (SymmetricAlgebra.translation y).toAlgHom) p = (SymmetricAlgebra.translation (x + y)).toAlgHom p
  congr 1
  refine SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ ?_
  change SymmetricAlgebra.translation x
      (SymmetricAlgebra.translation y (SymmetricAlgebra.ι K H h)) =
    SymmetricAlgebra.translation (x + y) (SymmetricAlgebra.ι K H h)
  simp [SymmetricAlgebra.translation_ι, add_assoc]

/-- **Deformed central character of `FormalVerma b B (w · lam)`**. -/
theorem deformedCentralCharacter_formalWeight_dotAction (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (lam : Dual K H)
    (w : (IsKilling.rootSystem H).weylGroup) (z : Subalgebra.center K U) :
    deformedCentralCharacter b (MvPowerSeries (Fin (Module.finrank K H)) K)
        (formalWeight B (dotAction (IsKilling.rootSystem H) b w lam)) z =
      embedAt B (w • (lam + weylVector (IsKilling.rootSystem H) b)) (hcProjectionLinear b z) := by
  rw [deformedCentralCharacter_apply, lift_formalWeight_eq_embedAt,
    embedAt_eq_toMvPowerSeries_translation, embedAt_eq_toMvPowerSeries_translation]
  have hhc : hcProjection b z =
      SymmetricAlgebra.translation (weylVector (IsKilling.rootSystem H) b)
        (hcProjectionLinear b z) := by
    rw [hcProjectionLinear_apply, translation_translation, add_neg_cancel,
      SymmetricAlgebra.translation_zero, AlgEquiv.coe_refl, id_eq]
  rw [hhc, translation_translation, dotAction_def, sub_add_cancel]

theorem deformedCentralCharacter_formalWeight_eq_weylAct (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (lam : Dual K H)
    (w : (IsKilling.rootSystem H).weylGroup) (z : Subalgebra.center K U) :
    deformedCentralCharacter b (MvPowerSeries (Fin (Module.finrank K H)) K)
        (formalWeight B (dotAction (IsKilling.rootSystem H) b w lam)) z =
      toMvPowerSeries B (weylAct H w
        (SymmetricAlgebra.translation (lam + weylVector (IsKilling.rootSystem H) b)
          (hcProjectionLinear b z))) := by
  rw [deformedCentralCharacter_formalWeight_dotAction, embedAt_eq_toMvPowerSeries_translation,
    weylAct_translation,
    weylAct_of_mem_linearInvariants (hcProjectionLinear_mem_linearInvariants b z)]

/-- Degree-1 part extraction `Rhat →ₗ[K] H` via `constantCoeff ∘ pderiv`. -/
noncomputable def rhatDeg1 (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    MvPowerSeries (Fin (Module.finrank K H)) K →ₗ[K] H where
  toFun g := ∑ i, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i g) • B i
  map_add' _ _ := by simp only [map_add, add_smul, Finset.sum_add_distrib]
  map_smul' c g := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(MvPowerSeries.pderiv i).map_smul, Algebra.smul_def, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, map_mul, MvPowerSeries.constantCoeff_C, mul_smul]

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] in
theorem rhatDeg1_C (B : Module.Basis (Fin (Module.finrank K H)) K H) (c : K) :
    rhatDeg1 B (MvPowerSeries.C c) = 0 := by
  change ∑ i, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (MvPowerSeries.C c)) • B i = 0
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [MvPowerSeries.pderiv_C, map_zero, zero_smul]

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] in
theorem rhatDeg1_toMvPowerSeries_ι (B : Module.Basis (Fin (Module.finrank K H)) K H) (h : H) :
    rhatDeg1 B (toMvPowerSeries B (SymmetricAlgebra.ι K H h)) = h := by
  classical
  have hexp : toMvPowerSeries B (SymmetricAlgebra.ι K H h) =
      ∑ j, MvPowerSeries.C (B.repr h j) * MvPowerSeries.X j := by
    conv_lhs => rw [← B.sum_repr h, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, toMvPowerSeries_ι_basis, Algebra.smul_def,
      MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  change ∑ i, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i _) • B i = h
  rw [hexp]
  have hterm (i : Fin (Module.finrank K H)) :
      MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i
        (∑ j, MvPowerSeries.C (B.repr h j) * MvPowerSeries.X j)) = B.repr h i := by
    rw [map_sum, map_sum, Finset.sum_eq_single i]
    · rw [Derivation.leibniz, MvPowerSeries.pderiv_C, MvPowerSeries.pderiv_X_self,
        smul_zero, add_zero, smul_eq_mul, mul_one, MvPowerSeries.constantCoeff_C]
    · intro j _ hji
      rw [Derivation.leibniz, MvPowerSeries.pderiv_C, MvPowerSeries.pderiv_X_of_ne hji,
        smul_zero, smul_zero, add_zero, map_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  simp_rw [hterm]
  exact B.sum_repr h

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] in
theorem rhatDeg1_mul (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (g₁ g₂ : MvPowerSeries (Fin (Module.finrank K H)) K) :
    rhatDeg1 B (g₁ * g₂) =
      MvPowerSeries.constantCoeff g₂ • rhatDeg1 B g₁ +
        MvPowerSeries.constantCoeff g₁ • rhatDeg1 B g₂ := by
  change ∑ i, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i (g₁ * g₂)) • B i =
    MvPowerSeries.constantCoeff g₂ •
      (∑ i, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i g₁) • B i) +
    MvPowerSeries.constantCoeff g₁ •
      (∑ i, MvPowerSeries.constantCoeff (MvPowerSeries.pderiv i g₂) • B i)
  rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, add_smul,
    smul_smul, smul_smul, add_comm]

theorem rhatDeg1_weylAct (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (w : (IsKilling.rootSystem H).weylGroup) (p : SymmetricAlgebra K H) :
    rhatDeg1 B (toMvPowerSeries B (weylAct H w p)) =
      weylCorootRep H w (rhatDeg1 B (toMvPowerSeries B p)) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap c =>
    rw [AlgEquiv.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, rhatDeg1_C, map_zero]
  | ι h => rw [weylAct_ι, rhatDeg1_toMvPowerSeries_ι, rhatDeg1_toMvPowerSeries_ι]
  | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
  | mul p₁ p₂ h₁ h₂ =>
    have hw_cc (q : SymmetricAlgebra K H) :
        MvPowerSeries.constantCoeff (toMvPowerSeries B (weylAct H w q)) =
          MvPowerSeries.constantCoeff (toMvPowerSeries B q) := by
      have h0 : SymmetricAlgebra.algebraMapInv (weylAct H w q) =
          SymmetricAlgebra.algebraMapInv q := by
        have h1 := lift_weylAct (H := H) w (0 : Dual K H) q
        rw [smul_zero] at h1
        exact h1
      rw [constantCoeff_toMvPowerSeries, constantCoeff_toMvPowerSeries, h0]
    conv_lhs => rw [map_mul, map_mul, rhatDeg1_mul]
    conv_rhs => rw [map_mul, rhatDeg1_mul]
    rw [hw_cc, hw_cc, map_add, map_smul, map_smul, h₁, h₂]

/-- For regular `x : Dual K H`, the degree-1 parts of `embedAt B x p` (`p ∈ linearInvariants H`)
span `H`. -/
theorem span_rhatDeg1_embedAt_regular (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) {x : Dual K H}
    (hreg : ∀ α ∈ posRootsFinset (IsKilling.rootSystem H) b,
      x ((IsKilling.rootSystem H).coroot α) ≠ 0) :
    Submodule.span K {h : H | ∃ p ∈ linearInvariants H, rhatDeg1 B (embedAt B x p) = h} = ⊤ := by
  classical
  obtain ⟨f, _, _, _, _, _, c, hc0, hJac⟩ := exists_basicInvariants_and_jacobian b B
  let Mg := Matrix.of fun i j ↦
    MvPowerSeries.pderiv j (embedAt B x (f i : SymmetricAlgebra K H))
  let J : Matrix (Fin (Module.finrank K H)) (Fin (Module.finrank K H)) K :=
    MvPowerSeries.constantCoeff.mapMatrix Mg
  have hJdet : J.det = c * ∏ α ∈ posRootsFinset (IsKilling.rootSystem H) b,
      x ((IsKilling.rootSystem H).coroot α) := by
    rw [← RingHom.map_det, det_pderiv_embedAt, constantCoeff_embedAt, hJac, map_mul,
      AlgHom.commutes, weylDiscriminant_def, map_prod]; simp
  have hJunit : IsUnit J.det := by
    rw [hJdet]; exact isUnit_iff_ne_zero.mpr (mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr hreg))
  refine top_le_iff.mp fun h _ ↦ ?_
  rw [← B.sum_repr h]
  refine sum_mem fun k _ ↦ Submodule.smul_mem _ _ ?_
  have hBk : B k = ∑ i, (J⁻¹ k i) • rhatDeg1 B (embedAt B x (f i : SymmetricAlgebra K H)) := by
    change B k = ∑ i, (J⁻¹ k i) • ∑ j, J i j • B j
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoeff (j : Fin (Module.finrank K H)) :
        (∑ i, J⁻¹ k i * J i j) • B j = if j = k then B k else 0 := by
      have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul J hJunit) k) j
      simp only [Matrix.mul_apply, Matrix.one_apply] at hmul
      by_cases hjk : j = k
      · subst hjk; simp [hmul]
      · have hkj : k ≠ j := Ne.symm hjk
        simp [hmul, hjk, hkj]
    simp_rw [← Finset.sum_smul, hcoeff]
    simp
  rw [hBk]
  exact sum_mem fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨(f i : SymmetricAlgebra K H), (f i).2, rfl⟩)

end FormalDeformedVerma

/-! ### 2. Generic Fiber Over `Q = FractionRing Rhat` -/

section GenericFiber

/-- The generic deformed weight over `Q := FractionRing Rhat`. -/
noncomputable def genericWeight (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) : H →ₗ[K] FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K) :=
  (IsScalarTower.toAlgHom K (MvPowerSeries (Fin (Module.finrank K H)) K)
    (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K))).toLinearMap.comp
    (formalWeight B lam)

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L]
  [H.IsCartanSubalgebra] in
theorem genericWeight_apply (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) (h : H) :
    genericWeight B lam h =
      algebraMap (MvPowerSeries (Fin (Module.finrank K H)) K)
        (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K)) (formalWeight B lam h) := by
  rw [genericWeight]; rfl

/-- **The generic deformed Verma module** `M_Q(lam)` over `Q = FractionRing Rhat`. -/
abbrev GenericVerma (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (lam : Dual K H) :=
  DeformedVerma b (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K)) (genericWeight B lam)

theorem deformedCentralCharacter_genericWeight (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (lam : Dual K H)
    (z : Subalgebra.center K U) :
    deformedCentralCharacter b (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K))
        (genericWeight B lam) z =
      algebraMap (MvPowerSeries (Fin (Module.finrank K H)) K)
        (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K))
        (deformedCentralCharacter b (MvPowerSeries (Fin (Module.finrank K H)) K)
          (formalWeight B lam) z) := by
  have hcomp : SymmetricAlgebra.lift (genericWeight B lam) =
      (IsScalarTower.toAlgHom K (MvPowerSeries (Fin (Module.finrank K H)) K)
        (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K))).comp
        (SymmetricAlgebra.lift (formalWeight B lam)) :=
    SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ by simp [genericWeight]
  rw [deformedCentralCharacter_apply, deformedCentralCharacter_apply]
  exact AlgHom.congr_fun hcomp (hcProjection b z)

/-- Faithfulness of the action of `RS.weylGroup` on `Dual K H`. -/
theorem eq_of_forall_smul_dual_eq {u v : (IsKilling.rootSystem H).weylGroup}
    (h : ∀ y : Dual K H, u • y = v • y) : u = v := by
  apply (IsKilling.rootSystem H).weylGroupToPerm_injective
  refine Equiv.ext fun α ↦ (IsKilling.rootSystem H).root.injective ?_
  rw [← RootPairing.weylGroup_apply_root, ← RootPairing.weylGroup_apply_root, h]

/-- Faithfulness of `weylCorootRep H` on `RS.weylGroup`. -/
theorem eq_of_weylCorootRep_eq {u v : (IsKilling.rootSystem H).weylGroup}
    (h : weylCorootRep H u = weylCorootRep H v) : u = v := by
  have hinv : weylCorootRep H u⁻¹ = weylCorootRep H v⁻¹ := by
    refine LinearMap.ext fun x ↦ ?_
    have hv' := congrArg
      (fun f : Module.End K H ↦ weylCorootRep H v⁻¹ (f (weylCorootRep H u⁻¹ x))) h
    have hL : weylCorootRep H u (weylCorootRep H u⁻¹ x) = x := by
      rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
    have hR : weylCorootRep H v⁻¹ (weylCorootRep H v (weylCorootRep H u⁻¹ x)) =
        weylCorootRep H u⁻¹ x := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
    rw [hL, hR] at hv'
    exact hv'.symm
  refine eq_of_forall_smul_dual_eq fun y ↦ LinearMap.ext fun h' ↦ ?_
  have h1 := lift_weylAct (H := H) u⁻¹ y (SymmetricAlgebra.ι K H h')
  have h2 := lift_weylAct (H := H) v⁻¹ y (SymmetricAlgebra.ι K H h')
  rw [weylAct_ι, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply, inv_inv] at h1 h2
  rw [← h1, ← h2, hinv]

/-- **Pairwise distinct central characters on the generic fiber**. -/
theorem deformedCentralCharacter_genericWeight_injective (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) {lam : Dual K H}
    (hreg : ∀ α ∈ posRootsFinset (IsKilling.rootSystem H) b,
      (lam + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot α) ≠ 0) :
    Function.Injective fun w : (IsKilling.rootSystem H).weylGroup ↦
      deformedCentralCharacter b (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K))
        (genericWeight B (dotAction (IsKilling.rootSystem H) b w lam)) := by
  intro u v huv
  let x := lam + weylVector (IsKilling.rootSystem H) b
  have heq_deg1 : ∀ p ∈ linearInvariants H,
      weylCorootRep H u (rhatDeg1 B (embedAt B x p)) =
        weylCorootRep H v (rhatDeg1 B (embedAt B x p)) := by
    intro p hp
    let z := (harishChandraLinearIso b).symm ⟨p, hp⟩
    have hz' : hcProjectionLinear b z = p :=
      hcProjectionLinear_harishChandraLinearIso_symm_apply b ⟨p, hp⟩
    have hval := IsFractionRing.injective (MvPowerSeries (Fin (Module.finrank K H)) K)
      (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K))
      (by simpa only [deformedCentralCharacter_genericWeight] using AlgHom.congr_fun huv z)
    rw [deformedCentralCharacter_formalWeight_eq_weylAct,
      deformedCentralCharacter_formalWeight_eq_weylAct, hz'] at hval
    have h1 := congrArg (rhatDeg1 B) hval
    rw [rhatDeg1_weylAct, rhatDeg1_weylAct, ← embedAt_eq_toMvPowerSeries_translation] at h1
    exact h1
  refine eq_of_weylCorootRep_eq (LinearMap.ext_on (span_rhatDeg1_embedAt_regular b B hreg) ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact heq_deg1 p hp

/-- **Zero `Hom` between distinct generic Verma modules**. -/
theorem genericVerma_hom_eq_zero_of_ne (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) {lam : Dual K H}
    (hreg : ∀ α ∈ posRootsFinset (IsKilling.rootSystem H) b,
      (lam + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot α) ≠ 0)
    {u v : (IsKilling.rootSystem H).weylGroup} (huv : u ≠ v)
    (φ : GenericVerma b B (dotAction (IsKilling.rootSystem H) b u lam) →ₗ[FractionRing
        (MvPowerSeries (Fin (Module.finrank K H)) K) ⊗[K] U]
      GenericVerma b B (dotAction (IsKilling.rootSystem H) b v lam)) :
    φ = 0 := by
  have hne := (deformedCentralCharacter_genericWeight_injective b B hreg).ne huv
  obtain ⟨z, hz⟩ : ∃ z,
      deformedCentralCharacter b _
        (genericWeight B (dotAction (IsKilling.rootSystem H) b u lam)) z ≠
      deformedCentralCharacter b _
        (genericWeight B (dotAction (IsKilling.rootSystem H) b v lam)) z := by
    by_contra hall; push Not at hall; exact hne (AlgHom.ext hall)
  ext m
  have h1 : deformedCentralCharacter b _ (genericWeight B (dotAction _ b u lam)) z • φ m =
      deformedCentralCharacter b _ (genericWeight B (dotAction _ b v lam)) z • φ m := by
    rw [← map_smul_algebra_deformedVermaHom, ← center_smul_deformedVerma, φ.map_smul,
      center_smul_deformedVerma]
  have hsub : (deformedCentralCharacter b _ (genericWeight B (dotAction _ b u lam)) z -
      deformedCentralCharacter b _ (genericWeight B (dotAction _ b v lam)) z) • φ m = 0 := by
    rw [sub_smul, h1, sub_self]
  exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hz)

/-- **Irreducibility of every generic Verma module** `GenericVerma b B lam`. -/
theorem isSimpleModule_genericVerma (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (lam : Dual K H) :
    IsSimpleModule (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K) ⊗[K] U)
      (GenericVerma b B lam) := by
  let Rhat := MvPowerSeries (Fin (Module.finrank K H)) K
  let Q := FractionRing Rhat
  rw [isSimpleModule_iff]
  have _ : Nontrivial (Submodule (Q ⊗[K] U) (GenericVerma b B lam)) :=
    ⟨⟨⊥, ⊤, fun h ↦ deformedVermaGenerator_ne_zero b Q (genericWeight B lam)
      (by rw [← Submodule.mem_bot (R := Q ⊗[K] U), h]; exact Submodule.mem_top)⟩⟩
  refine ⟨fun N ↦ ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    obtain ⟨γ, v, -, hvN, hv0, hwt, hpos⟩ := exists_singular_vector_of_ne_bot b hN
    have hγ0 : γ = 0 := by
      by_contra hγne
      have hcas := casimir_eq_zero_of_singular_vector b hv0 hwt hpos
      have hrhat : (2 : Rhat) * formalWeight B lam ((IsKilling.cartanEquivDual H).symm γ) +
          algebraMap K Rhat
            (invForm ((2 : K) • weylVector (IsKilling.rootSystem H) b - γ) γ) = 0 := by
        apply IsFractionRing.injective Rhat Q
        rw [map_add, map_mul, map_ofNat, map_zero, ← IsScalarTower.algebraMap_apply K Rhat Q]
        exact hcas
      have hdeg := congrArg (rhatDeg1 B) hrhat
      have h2C : (2 : Rhat) = algebraMap K Rhat (2 : K) := by rw [map_ofNat]
      rw [formalWeight_apply, mul_add, map_add, map_add, map_zero, h2C, ← Algebra.smul_def,
        ← Algebra.smul_def, map_smul, map_smul, MvPowerSeries.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply, rhatDeg1_C, rhatDeg1_C, smul_zero, zero_add,
        add_zero, rhatDeg1_toMvPowerSeries_ι] at hdeg
      exact hγne ((IsKilling.cartanEquivDual H).symm.map_eq_zero_iff.mp
        ((smul_eq_zero.mp hdeg).resolve_left two_ne_zero))
    obtain ⟨a, ha⟩ := eq_smul_deformedVermaGenerator_of_weight b Q (genericWeight B lam)
      (fun h ↦ by simpa [hγ0] using hwt h)
    have ha0 : a ≠ 0 := fun hz ↦ hv0 (by rw [ha, hz, zero_smul])
    have hgenN : deformedVermaGenerator b Q (genericWeight B lam) ∈ N := by
      have : a⁻¹ • v ∈ N := by rw [← algebraMap_smul (Q ⊗[K] U)]; exact N.smul_mem _ hvN
      rwa [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul] at this
    rw [eq_top_iff, ← span_deformedVermaGenerator_eq_top b Q (genericWeight B lam),
      Submodule.span_singleton_le_iff_mem]
    exact hgenN

/-- **Endomorphism algebra of the direct sum of generic Verma modules**:
`Module.End (Q ⊗[K] U(L)) (∀ w : W, GenericVerma b B (w · lam)) ≃ₐ[Q] (W → Q)`. -/
noncomputable def genericVermaPiEndEquiv (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) {lam : Dual K H}
    (hreg : ∀ α ∈ posRootsFinset (IsKilling.rootSystem H) b,
      (lam + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot α) ≠ 0) :
    Module.End (FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K) ⊗[K] U)
      (∀ w : (IsKilling.rootSystem H).weylGroup,
        GenericVerma b B (dotAction (IsKilling.rootSystem H) b w lam)) ≃ₐ[
      FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K)]
      ((IsKilling.rootSystem H).weylGroup →
        FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K)) := by
  classical
  let Q := FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K)
  let W := (IsKilling.rootSystem H).weylGroup
  have _ : Finite W := Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective
  let _ : Fintype W := Fintype.ofFinite W
  let M : W → Type v := fun w ↦ GenericVerma b B (dotAction (IsKilling.rootSystem H) b w lam)
  let diag : (W → Q) →ₐ[Q] Module.End (Q ⊗[K] U) (∀ w : W, M w) :=
    { toFun := fun f ↦
        { toFun := fun x w ↦ f w • x w
          map_add' := fun x y ↦ funext fun w ↦ smul_add (f w) (x w) (y w)
          map_smul' := fun r x ↦ funext fun w ↦ by
            change f w • (r • x w) = r • (f w • x w); exact (smul_comm r (f w) (x w)).symm }
      map_one' := LinearMap.ext fun x ↦ funext fun w ↦ one_smul Q (x w)
      map_mul' := fun f g ↦ LinearMap.ext fun x ↦ funext fun w ↦ mul_smul (f w) (g w) (x w)
      map_zero' := LinearMap.ext fun x ↦ funext fun w ↦ zero_smul Q (x w)
      map_add' := fun f g ↦ LinearMap.ext fun x ↦ funext fun w ↦ add_smul (f w) (g w) (x w)
      commutes' := fun _ ↦ LinearMap.ext fun _ ↦ funext fun _ ↦ rfl }
  refine (AlgEquiv.ofBijective diag ⟨fun f₁ f₂ h ↦ funext fun w ↦ ?_, fun φ ↦ ?_⟩).symm
  · have hval := congrFun (LinearMap.congr_fun h (Pi.single w (deformedVermaGenerator b Q _))) w
    simp only [diag, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.single_eq_same] at hval
    exact smul_left_injective Q (deformedVermaGenerator_ne_zero b Q _) hval
  · let block (u v : W) : M u →ₗ[Q ⊗[K] U] M v :=
      (LinearMap.proj v).comp (φ.comp (LinearMap.single (Q ⊗[K] U) M u))
    refine ⟨fun w ↦ deformedVermaEndEquiv b Q _ (block w w),
      LinearMap.ext fun x ↦ funext fun v ↦ ?_⟩
    have hx : x = ∑ u : W, LinearMap.single (Q ⊗[K] U) M u (x u) := by
      ext w; simp [Finset.sum_apply]
    conv_rhs => rw [hx, map_sum]
    rw [Finset.sum_apply, Finset.sum_eq_single v]
    · exact (deformedVermaEndEquiv_apply_smul b Q _ (block v v) (x v)).symm
    · intro u _ huv
      have h0 : block u v = 0 := genericVerma_hom_eq_zero_of_ne b B hreg huv (block u v)
      exact LinearMap.congr_fun h0 (x u)
    · intro hv; exact absurd (Finset.mem_univ v) hv

end GenericFiber

/-! ### 3. Codimension-1 Hyperplane Localization `Rhat_α` and Residue Field `L_α` -/

section HyperplaneFiber

/-- The linear power series `ℓ_α := toMvPowerSeries B (ι (coroot α))` in `Rhat`. -/
noncomputable def formalCoroot (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) : MvPowerSeries (Fin (Module.finrank K H)) K :=
  toMvPowerSeries B (SymmetricAlgebra.ι K H ((IsKilling.rootSystem H).coroot α))

theorem formalCoroot_def (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) :
    formalCoroot B α =
      toMvPowerSeries B (SymmetricAlgebra.ι K H ((IsKilling.rootSystem H).coroot α)) := by
  rw [formalCoroot]

theorem constantCoeff_formalCoroot (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) :
    MvPowerSeries.constantCoeff (formalCoroot B α) = 0 := by
  rw [formalCoroot, constantCoeff_toMvPowerSeries, SymmetricAlgebra.algebraMapInv_ι]

theorem prime_formalCoroot (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) :
    Prime (formalCoroot B α) := by
  have hlin : formalCoroot B α =
      ∑ i, MvPowerSeries.C (B.repr ((IsKilling.rootSystem H).coroot α) i) * MvPowerSeries.X i := by
    rw [formalCoroot]
    conv_lhs => rw [← B.sum_repr ((IsKilling.rootSystem H).coroot α), map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, toMvPowerSeries_ι_basis, Algebra.smul_def,
      MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hlin]
  refine MvPowerSeries.prime_linearForm fun h0 ↦ coroot_ne_zero α ?_
  exact B.repr.injective (Finsupp.ext fun i ↦ by
    rw [map_zero, Finsupp.zero_apply]; exact congrFun h0 i)

/-- The prime height-1 ideal `(ℓ_α) ⊂ Rhat`. -/
noncomputable def formalCorootPrime (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) : Ideal (MvPowerSeries (Fin (Module.finrank K H)) K) :=
  Ideal.span {formalCoroot B α}

instance isPrime_formalCorootPrime (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) : (formalCorootPrime B α).IsPrime :=
  (Ideal.span_singleton_prime (prime_formalCoroot B α).ne_zero).mpr (prime_formalCoroot B α)

/-- **Codimension-1 localization `Rhat_α := Localization.AtPrime (ℓ_α)`**. -/
abbrev LocalRingAtRoot (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) :=
  Localization.AtPrime (formalCorootPrime B α)

/-- **Codimension-1 residue field `L_α := FractionRing (Rhat ⧸ (ℓ_α))`**. -/
abbrev HyperplaneField (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) :=
  FractionRing (MvPowerSeries (Fin (Module.finrank K H)) K ⧸ formalCorootPrime B α)

/-- The canonical `K`-algebra map `Rhat →ₐ[K] L_α`. -/
noncomputable def hyperplaneQuotMap (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) :
    MvPowerSeries (Fin (Module.finrank K H)) K →ₐ[K] HyperplaneField B α :=
  (IsScalarTower.toAlgHom K
    (MvPowerSeries (Fin (Module.finrank K H)) K ⧸ formalCorootPrime B α)
    (HyperplaneField B α)).comp (Ideal.Quotient.mkₐ K (formalCorootPrime B α))

/-- Kernel characterization: `hyperplaneQuotMap B α g = 0 ↔ formalCoroot B α ∣ g`. -/
theorem hyperplaneQuotMap_eq_zero_iff (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) (g : MvPowerSeries (Fin (Module.finrank K H)) K) :
    hyperplaneQuotMap B α g = 0 ↔ formalCoroot B α ∣ g := by
  let Q₀ := MvPowerSeries (Fin (Module.finrank K H)) K ⧸ formalCorootPrime B α
  have hinj := IsFractionRing.injective Q₀ (HyperplaneField B α)
  change algebraMap Q₀ (HyperplaneField B α) (Ideal.Quotient.mk (formalCorootPrime B α) g) = 0 ↔ _
  rw [← map_zero (algebraMap Q₀ (HyperplaneField B α)), hinj.eq_iff,
    Ideal.Quotient.eq_zero_iff_mem, formalCorootPrime, Ideal.mem_span_singleton]

/-- The hyperplane deformed weight `H →ₗ[K] L_α`. -/
noncomputable def hyperplaneWeight (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) (lam : Dual K H) : H →ₗ[K] HyperplaneField B α :=
  (hyperplaneQuotMap B α).toLinearMap.comp (formalWeight B lam)

theorem hyperplaneWeight_apply (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) (lam : Dual K H) (h : H) :
    hyperplaneWeight B α lam h = hyperplaneQuotMap B α (formalWeight B lam h) := by
  rw [hyperplaneWeight]; rfl

/-- **The hyperplane deformed Verma module** `M_{L_α}(lam)` over `L_α`. -/
abbrev HyperplaneVerma (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) (lam : Dual K H) :=
  DeformedVerma b (HyperplaneField B α) (hyperplaneWeight B α lam)

theorem deformedCentralCharacter_hyperplaneWeight (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) (lam : Dual K H)
    (z : Subalgebra.center K U) :
    deformedCentralCharacter b (HyperplaneField B α) (hyperplaneWeight B α lam) z =
      hyperplaneQuotMap B α (deformedCentralCharacter b
        (MvPowerSeries (Fin (Module.finrank K H)) K) (formalWeight B lam) z) := by
  have hcomp : SymmetricAlgebra.lift (hyperplaneWeight B α lam) =
      (hyperplaneQuotMap B α).comp (SymmetricAlgebra.lift (formalWeight B lam)) :=
    SymmetricAlgebra.algHom_ext <| LinearMap.ext fun h ↦ by simp [hyperplaneWeight]
  rw [deformedCentralCharacter_apply, deformedCentralCharacter_apply]
  exact AlgHom.congr_fun hcomp (hcProjection b z)

theorem hyperplaneWeight_coroot (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) (lam : Dual K H) :
    hyperplaneWeight B α lam ((IsKilling.rootSystem H).coroot α) =
      algebraMap K (HyperplaneField B α) (lam ((IsKilling.rootSystem H).coroot α)) := by
  rw [hyperplaneWeight, LinearMap.comp_apply, AlgHom.toLinearMap_apply, formalWeight_apply,
    map_add, show MvPowerSeries.C (lam ((IsKilling.rootSystem H).coroot α)) =
      algebraMap K (MvPowerSeries (Fin (Module.finrank K H)) K)
        (lam ((IsKilling.rootSystem H).coroot α)) by
      rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply],
    AlgHom.commutes,
    show toMvPowerSeries B (SymmetricAlgebra.ι K H ((IsKilling.rootSystem H).coroot α)) =
      formalCoroot B α from rfl,
    (hyperplaneQuotMap_eq_zero_iff B α _).mpr dvd_rfl, add_zero]

/-- If `formalCoroot B α ∣ g`, then `rhatDeg1 B g` is a scalar multiple of `RS.coroot α`. -/
theorem exists_smul_coroot_of_formalCoroot_dvd (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) {g : MvPowerSeries (Fin (Module.finrank K H)) K}
    (hdvd : formalCoroot B α ∣ g) :
    ∃ c : K, rhatDeg1 B g = c • (IsKilling.rootSystem H).coroot α := by
  obtain ⟨q, rfl⟩ := hdvd
  refine ⟨MvPowerSeries.constantCoeff q, ?_⟩
  rw [rhatDeg1_mul, constantCoeff_formalCoroot, zero_smul, add_zero, formalCoroot,
    rhatDeg1_toMvPowerSeries_ι]

/-- **Hyperplane central character pairs**: on `L_α`, for regular `lam + ρ`,
`χ_{L_α}(u · lam) = χ_{L_α}(v · lam) ↔ v = u ∨ v = s_α * u`. -/
theorem deformedCentralCharacter_hyperplaneWeight_eq_iff (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) {lam : Dual K H}
    (hreg : ∀ β ∈ posRootsFinset (IsKilling.rootSystem H) b,
      (lam + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot β) ≠ 0)
    (u v : (IsKilling.rootSystem H).weylGroup) :
    deformedCentralCharacter b (HyperplaneField B α)
        (hyperplaneWeight B α (dotAction (IsKilling.rootSystem H) b u lam)) =
      deformedCentralCharacter b (HyperplaneField B α)
        (hyperplaneWeight B α (dotAction (IsKilling.rootSystem H) b v lam)) ↔
      v = u ∨ v = RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α * u := by
  let sα := RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α
  constructor
  · intro huv
    have hrange : ∀ h : H, ∃ c : K, weylCorootRep H u h - weylCorootRep H v h =
        c • (IsKilling.rootSystem H).coroot α := by
      let S : Submodule K H :=
        { carrier := {h | ∃ c : K, weylCorootRep H u h - weylCorootRep H v h =
            c • (IsKilling.rootSystem H).coroot α}
          add_mem' := fun ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
            simp only [map_add, add_smul, ← h₁, ← h₂]; abel⟩
          zero_mem' := ⟨0, by simp⟩
          smul_mem' := fun a _ ⟨c, hc⟩ ↦ ⟨a * c, by
            simp only [map_smul, ← smul_sub, hc, mul_smul]⟩ }
      have htop : S = ⊤ := by
        rw [eq_top_iff, ← span_rhatDeg1_embedAt_regular b B hreg, Submodule.span_le]
        rintro _ ⟨p, hp, rfl⟩
        let z := (harishChandraLinearIso b).symm ⟨p, hp⟩
        have hz' : hcProjectionLinear b z = p :=
          hcProjectionLinear_harishChandraLinearIso_symm_apply b ⟨p, hp⟩
        have hsub0 : hyperplaneQuotMap B α
            (deformedCentralCharacter b _ (formalWeight B (dotAction _ b u lam)) z -
             deformedCentralCharacter b _ (formalWeight B (dotAction _ b v lam)) z) = 0 := by
          rw [map_sub, ← deformedCentralCharacter_hyperplaneWeight,
            ← deformedCentralCharacter_hyperplaneWeight, AlgHom.congr_fun huv z, sub_self]
        obtain ⟨c, hc⟩ := exists_smul_coroot_of_formalCoroot_dvd B α
          ((hyperplaneQuotMap_eq_zero_iff B α _).mp hsub0)
        rw [deformedCentralCharacter_formalWeight_eq_weylAct,
          deformedCentralCharacter_formalWeight_eq_weylAct, hz', map_sub, rhatDeg1_weylAct,
          rhatDeg1_weylAct, ← embedAt_eq_toMvPowerSeries_translation] at hc
        exact ⟨c, hc⟩
      intro h; have hm : h ∈ S := by rw [htop]; exact Submodule.mem_top
      exact hm
    let g : (IsKilling.rootSystem H).weylGroup := v * u⁻¹
    have hfix_perp (y : Dual K H) (hy : y ((IsKilling.rootSystem H).coroot α) = 0) :
        g⁻¹ • y = y := by
      ext h
      have h1 := lift_weylAct (H := H) g y (SymmetricAlgebra.ι K H h)
      rw [weylAct_ι, SymmetricAlgebra.lift_ι_apply, SymmetricAlgebra.lift_ι_apply] at h1
      rw [← h1]
      obtain ⟨c, hc⟩ := hrange (weylCorootRep H u⁻¹ h)
      have hsub : weylCorootRep H g h = h - c • (IsKilling.rootSystem H).coroot α := by
        have hg : weylCorootRep H g h = weylCorootRep H v (weylCorootRep H u⁻¹ h) := by
          simp [g, map_mul]
        have hu : weylCorootRep H u (weylCorootRep H u⁻¹ h) = h := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
        rw [hg]; rw [hu] at hc
        exact eq_sub_of_add_eq (by rw [← hc]; abel)
      rw [hsub, map_sub, map_smul, hy, smul_zero, sub_zero]
    have hα_nz : (α : Weight K H L).IsNonZero := H.isNonZero_coe_root α
    have hnorm : invForm ((IsKilling.rootSystem H).root α)
        ((IsKilling.rootSystem H).root α) ≠ 0 := by
      rw [IsKilling.rootSystem_root_apply]
      exact invForm_self_ne_zero hα_nz
    have hperp_iff (y : Dual K H) :
        y ((IsKilling.rootSystem H).coroot α) = 0 ↔
          invForm ((IsKilling.rootSystem H).root α) y = 0 := by
      have h1 := invForm_coroot_weight (H := H) y (α : Weight K H L)
      rw [← IsKilling.rootSystem_coroot_apply, ← IsKilling.rootSystem_root_apply] at h1
      rw [(invForm_isSymm (H := H)).eq]
      constructor
      · intro h0; rw [h0, zero_mul] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left two_ne_zero
      · intro h0; rw [h0, mul_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_right hnorm
    let c : K := invForm (g⁻¹ • (IsKilling.rootSystem H).root α) ((IsKilling.rootSystem H).root α) /
      invForm ((IsKilling.rootSystem H).root α) ((IsKilling.rootSystem H).root α)
    have hdecomp (y : Dual K H) : ∃ d : K, ∃ z : Dual K H,
        y = d • (IsKilling.rootSystem H).root α + z ∧
          invForm ((IsKilling.rootSystem H).root α) z = 0 := by
      refine ⟨invForm ((IsKilling.rootSystem H).root α) y /
          invForm ((IsKilling.rootSystem H).root α) ((IsKilling.rootSystem H).root α),
        y - (invForm ((IsKilling.rootSystem H).root α) y /
          invForm ((IsKilling.rootSystem H).root α) ((IsKilling.rootSystem H).root α)) •
            (IsKilling.rootSystem H).root α, by abel, ?_⟩
      simp only [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hnorm, sub_self]
    have hg_root : g⁻¹ • (IsKilling.rootSystem H).root α = c • (IsKilling.rootSystem H).root α := by
      set z₀ := g⁻¹ • (IsKilling.rootSystem H).root α - c • (IsKilling.rootSystem H).root α
      suffices z₀ = 0 from sub_eq_zero.mp this
      have hall : ∀ y : Dual K H, invForm z₀ y = 0 := fun y ↦ by
        obtain ⟨d, z, rfl, hz⟩ := hdecomp y
        have hz_fix : g⁻¹ • z = z := hfix_perp z ((hperp_iff z).mpr hz)
        have hz0_r : invForm z₀ ((IsKilling.rootSystem H).root α) = 0 := by
          simp only [z₀, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            c, div_mul_cancel₀ _ hnorm, sub_self]
        have hz0_z : invForm z₀ z = 0 := by
          simp only [z₀, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            hz, mul_zero, sub_zero]
          rw [← hz_fix, invForm_weylGroup_smul_left, inv_inv, smul_inv_smul, hz]
        simp only [map_add, map_smul, smul_eq_mul, hz0_r, hz0_z, mul_zero, add_zero]
      refine LinearMap.ext fun y : H ↦ ?_
      have h1 := hall (IsKilling.cartanEquivDual H y)
      rw [invForm_apply_apply, LinearEquiv.symm_apply_apply] at h1
      exact h1
    have hc2 : c * c = 1 := by
      have h1 : invForm (g⁻¹ • (IsKilling.rootSystem H).root α)
            (g⁻¹ • (IsKilling.rootSystem H).root α) =
          invForm ((IsKilling.rootSystem H).root α) ((IsKilling.rootSystem H).root α) := by
        rw [invForm_weylGroup_smul_left, inv_inv, smul_inv_smul]
      rw [hg_root, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        ← mul_assoc] at h1
      exact mul_right_cancel₀ hnorm (by simpa using h1)
    rcases mul_self_eq_one_iff.mp hc2 with hc1 | hcm1
    · left
      have hg1 : g = 1 := inv_eq_one.mp <| eq_of_forall_smul_dual_eq fun y ↦ by
        obtain ⟨d, z, rfl, hz⟩ := hdecomp y
        rw [smul_add, smul_comm, hg_root, hc1, one_smul, hfix_perp z ((hperp_iff z).mpr hz),
          one_smul]
      exact mul_inv_eq_one.mp hg1
    · right
      have hs_r : sα • (IsKilling.rootSystem H).root α = -(IsKilling.rootSystem H).root α := by
        change (IsKilling.rootSystem H).reflection α ((IsKilling.rootSystem H).root α) = _
        exact (IsKilling.rootSystem H).reflection_apply_self α
      have hs_inv : sα⁻¹ = sα := by
        refine eq_of_forall_smul_dual_eq fun y ↦ ?_
        have hsq : sα • (sα • y) = y := by
          obtain ⟨d, z, rfl, hz⟩ := hdecomp y
          have hs_z : sα • z = z := by
            change (IsKilling.rootSystem H).reflection α z = z
            rw [RootPairing.reflection_apply]
            have hcor0 : ((IsKilling.rootSystem H).coroot' α) z = 0 := (hperp_iff z).mpr hz
            rw [hcor0, zero_smul, sub_zero]
          rw [smul_add, smul_comm, hs_r, hs_z, smul_neg, smul_add, smul_neg, smul_comm, hs_r,
            smul_neg, neg_neg, hs_z]
        have h2 := congrArg (sα⁻¹ • ·) hsq
        rw [inv_smul_smul] at h2
        exact h2.symm
      have hgs : g = sα := by
        have hinv_eq : g⁻¹ = sα := eq_of_forall_smul_dual_eq fun y ↦ by
          obtain ⟨d, z, rfl, hz⟩ := hdecomp y
          have hs_z : sα • z = z := by
            change (IsKilling.rootSystem H).reflection α z = z
            rw [RootPairing.reflection_apply]
            have hcor0 : ((IsKilling.rootSystem H).coroot' α) z = 0 := (hperp_iff z).mpr hz
            rw [hcor0, zero_smul, sub_zero]
          rw [smul_add, smul_add, smul_comm g⁻¹, smul_comm sα, hg_root, hcm1, neg_one_smul, hs_r,
            hs_z, hfix_perp z ((hperp_iff z).mpr hz)]
        rw [← inv_inv g, hinv_eq, hs_inv]
      exact eq_mul_of_mul_inv_eq hgs
  · rintro (rfl | rfl)
    · rfl
    · ext z
      rw [deformedCentralCharacter_hyperplaneWeight, deformedCentralCharacter_hyperplaneWeight,
        ← sub_eq_zero, ← map_sub, hyperplaneQuotMap_eq_zero_iff,
        deformedCentralCharacter_formalWeight_eq_weylAct,
        deformedCentralCharacter_formalWeight_eq_weylAct]
      have hdvd := ι_coroot_dvd_sub_weylAct_ofIdx α
        (weylAct H u (SymmetricAlgebra.translation
          (lam + weylVector (IsKilling.rootSystem H) b) (hcProjectionLinear b z)))
      rw [← weylAct_mul] at hdvd
      obtain ⟨r, hr⟩ := hdvd
      refine ⟨toMvPowerSeries B r, ?_⟩
      have h1 := congrArg (toMvPowerSeries B) hr
      rw [map_sub, map_mul] at h1
      exact h1

/-- **Casimir classification of singular vectors on `L_α`**: any nonzero singular vector of lower
weight `μ - γ` (`γ ≠ 0`) in `HyperplaneVerma b B α lam` has `γ = (lam + ρ)(α^∨) • α`. -/
theorem eq_smul_root_of_singular_hyperplaneVerma (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) (lam : Dual K H)
    {γ : Dual K H} (hγ0 : γ ≠ 0) {v : HyperplaneVerma b B α lam} (hv : v ≠ 0)
    (hwt : ∀ h : H, ⁅(h : L), v⁆ =
      (hyperplaneWeight B α lam h - algebraMap K (HyperplaneField B α) (γ h)) • v)
    (hpos : ∀ x ∈ positiveNilradical H b, ⁅x, v⁆ = 0) :
    γ = (lam + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot α) •
      (IsKilling.rootSystem H).root α := by
  have hcas := casimir_eq_zero_of_singular_vector b hv hwt hpos
  have hrhat_div : formalCoroot B α ∣
      (2 : MvPowerSeries (Fin (Module.finrank K H)) K) *
        formalWeight B lam ((IsKilling.cartanEquivDual H).symm γ) +
      algebraMap K (MvPowerSeries (Fin (Module.finrank K H)) K)
        (invForm ((2 : K) • weylVector (IsKilling.rootSystem H) b - γ) γ) := by
    rw [← hyperplaneQuotMap_eq_zero_iff]
    simpa only [map_add, map_mul, map_ofNat, AlgHom.commutes, hyperplaneWeight,
      LinearMap.comp_apply, AlgHom.toLinearMap_apply] using hcas
  obtain ⟨c₀, hc₀⟩ := exists_smul_coroot_of_formalCoroot_dvd B α hrhat_div
  have hdeg : rhatDeg1 B ((2 : MvPowerSeries (Fin (Module.finrank K H)) K) *
      formalWeight B lam ((IsKilling.cartanEquivDual H).symm γ) +
      algebraMap K (MvPowerSeries (Fin (Module.finrank K H)) K)
        (invForm ((2 : K) • weylVector (IsKilling.rootSystem H) b - γ) γ)) =
      (2 : K) • (IsKilling.cartanEquivDual H).symm γ := by
    have h2C : (2 : MvPowerSeries (Fin (Module.finrank K H)) K) = algebraMap K _ (2 : K) := by
      rw [map_ofNat]
    rw [formalWeight_apply, mul_add, map_add, map_add, h2C, ← Algebra.smul_def, ← Algebra.smul_def,
      map_smul, map_smul, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      rhatDeg1_C, rhatDeg1_C, smul_zero, zero_add, add_zero, rhatDeg1_toMvPowerSeries_ι]
  rw [hdeg] at hc₀
  have hγ_mult : ∃ d : K, γ = d • (IsKilling.rootSystem H).root α := by
    have h1 := congrArg (IsKilling.cartanEquivDual H) hc₀
    rw [map_smul, map_smul, LinearEquiv.apply_symm_apply, IsKilling.rootSystem_coroot_apply,
      cartanEquivDual_coroot, ← IsKilling.rootSystem_root_apply, smul_smul] at h1
    refine ⟨(2 : K)⁻¹ * (c₀ * (2 * (invForm ((IsKilling.rootSystem H).root α)
      ((IsKilling.rootSystem H).root α))⁻¹)), ?_⟩
    have h2 := congrArg ((2 : K)⁻¹ • ·) h1
    simpa [smul_smul] using h2
  obtain ⟨d, rfl⟩ := hγ_mult
  have hd0 : d ≠ 0 := fun hz ↦ hγ0 (by rw [hz, zero_smul])
  have hcc : (2 : K) * lam ((IsKilling.cartanEquivDual H).symm
        (d • (IsKilling.rootSystem H).root α)) +
      invForm ((2 : K) • weylVector (IsKilling.rootSystem H) b -
        d • (IsKilling.rootSystem H).root α) (d • (IsKilling.rootSystem H).root α) = 0 := by
    obtain ⟨q, hq⟩ := hrhat_div
    have h1 := congrArg MvPowerSeries.constantCoeff hq
    simp only [map_add, map_mul, map_ofNat, constantCoeff_formalCoroot, zero_mul,
      formalWeight_apply, MvPowerSeries.constantCoeff_C, constantCoeff_toMvPowerSeries,
      SymmetricAlgebra.algebraMapInv_ι, add_zero, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply] at h1
    exact h1
  have hnorm : invForm ((IsKilling.rootSystem H).root α)
      ((IsKilling.rootSystem H).root α) ≠ 0 := by
    rw [IsKilling.rootSystem_root_apply]
    exact invForm_self_ne_zero (H.isNonZero_coe_root α)
  have hlam_inv : lam ((IsKilling.cartanEquivDual H).symm
      (d • (IsKilling.rootSystem H).root α)) =
      d * invForm lam ((IsKilling.rootSystem H).root α) := by
    rw [← invForm_apply_apply, map_smul, smul_eq_mul]
  rw [hlam_inv] at hcc
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at hcc
  have h2inv : 2 * invForm (lam + weylVector (IsKilling.rootSystem H) b)
        ((IsKilling.rootSystem H).root α) =
      (lam + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot α) *
        invForm ((IsKilling.rootSystem H).root α) ((IsKilling.rootSystem H).root α) := by
    have h1 := invForm_coroot_weight (H := H)
      (lam + weylVector (IsKilling.rootSystem H) b) (α : Weight K H L)
    rw [← IsKilling.rootSystem_coroot_apply, ← IsKilling.rootSystem_root_apply] at h1
    exact h1.symm
  have hfactor : d * ((lam + weylVector (IsKilling.rootSystem H) b)
        ((IsKilling.rootSystem H).coroot α) - d) *
      invForm ((IsKilling.rootSystem H).root α) ((IsKilling.rootSystem H).root α) = 0 := by
    have hadd : invForm (lam + weylVector (IsKilling.rootSystem H) b)
          ((IsKilling.rootSystem H).root α) =
        invForm lam ((IsKilling.rootSystem H).root α) +
          invForm (weylVector (IsKilling.rootSystem H) b)
            ((IsKilling.rootSystem H).root α) := by
      simp
    linear_combination hcc - d * h2inv + 2 * d * hadd
  have hd_eq : d = (lam + weylVector (IsKilling.rootSystem H) b)
      ((IsKilling.rootSystem H).coroot α) :=
    (sub_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hnorm)).resolve_left
      hd0)).symm
  rw [hd_eq]

/-- **Irreducibility of `HyperplaneVerma b B α (w · lam)` when `w⁻¹(α) < 0`** (for dominant
integral `lam`, in particular `lam = 0`). -/
theorem isSimpleModule_hyperplaneVerma_of_isNeg (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) {lam : Dual K H}
    (hdom : IsDominantIntegral b lam) {α : H.root} (hα : α ∈ posRoots (IsKilling.rootSystem H) b)
    {w : (IsKilling.rootSystem H).weylGroup}
    (hneg : ¬ b.IsPos ((IsKilling.rootSystem H).weylGroupToPerm w⁻¹ α)) :
    IsSimpleModule (HyperplaneField B α ⊗[K] U)
      (HyperplaneVerma b B α (dotAction (IsKilling.rootSystem H) b w lam)) := by
  let Lα := HyperplaneField B α
  let μ := hyperplaneWeight B α (dotAction (IsKilling.rootSystem H) b w lam)
  rw [isSimpleModule_iff]
  have _ : Nontrivial (Submodule (Lα ⊗[K] U) (DeformedVerma b Lα μ)) :=
    ⟨⟨⊥, ⊤, fun h ↦ deformedVermaGenerator_ne_zero b Lα μ
      (by rw [← Submodule.mem_bot (R := Lα ⊗[K] U), h]; exact Submodule.mem_top)⟩⟩
  refine ⟨fun N ↦ ?_⟩
  by_cases hN : N = ⊥
  · exact Or.inl hN
  · right
    obtain ⟨γ, v, hγcone, hvN, hv0, hwt, hpos⟩ := exists_singular_vector_of_ne_bot b hN
    have hγ0 : γ = 0 := by
      by_contra hγne
      have hγeq := eq_smul_root_of_singular_hyperplaneVerma b B α
        (dotAction (IsKilling.rootSystem H) b w lam) hγne hv0 hwt hpos
      rw [dotAction_def, sub_add_cancel] at hγeq
      let γ' : H.root := (IsKilling.rootSystem H).weylGroupToPerm w⁻¹ α
      let β : H.root := (IsKilling.rootSystem H).reflectionPerm γ' γ'
      have hβpos : β ∈ posRoots (IsKilling.rootSystem H) b := by
        rw [mem_posRoots]
        change 0 < b.height ((IsKilling.rootSystem H).reflectionPerm γ' γ')
        rw [b.height_reflectionPerm, RootPairing.pairingIn_same]
        have hne0 : b.height γ' ≠ 0 := b.height_ne_zero γ'
        have hle0 : ¬ 0 < b.height γ' := hneg
        omega
      have hcor_neg : (w • (lam + weylVector (IsKilling.rootSystem H) b))
            ((IsKilling.rootSystem H).coroot α) =
          -((lam + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot β)) := by
        have h1 : (w • (lam + weylVector (IsKilling.rootSystem H) b))
              ((IsKilling.rootSystem H).coroot α) =
            (lam + weylVector (IsKilling.rootSystem H) b)
              ((IsKilling.rootSystem H).coroot γ') := by
          have h3 := invForm_coroot_weight (H := H)
            (w • (lam + weylVector (IsKilling.rootSystem H) b)) (α : Weight K H L)
          have h4 := invForm_coroot_weight (H := H)
            (lam + weylVector (IsKilling.rootSystem H) b) (γ' : Weight K H L)
          rw [← IsKilling.rootSystem_coroot_apply, ← IsKilling.rootSystem_root_apply] at h3 h4
          have hroot : w⁻¹ • (IsKilling.rootSystem H).root α =
              (IsKilling.rootSystem H).root γ' :=
            (IsKilling.rootSystem H).weylGroup_apply_root w⁻¹ α
          have hlen : invForm ((IsKilling.rootSystem H).root γ')
                ((IsKilling.rootSystem H).root γ') =
              invForm ((IsKilling.rootSystem H).root α) ((IsKilling.rootSystem H).root α) := by
            rw [← hroot, invForm_weylGroup_smul_left, inv_inv, smul_inv_smul]
          have hpair : invForm (w • (lam + weylVector (IsKilling.rootSystem H) b))
                ((IsKilling.rootSystem H).root α) =
              invForm (lam + weylVector (IsKilling.rootSystem H) b)
                ((IsKilling.rootSystem H).root γ') := by
            rw [invForm_weylGroup_smul_left, hroot]
          have hnorm : invForm ((IsKilling.rootSystem H).root α)
              ((IsKilling.rootSystem H).root α) ≠ 0 := by
            rw [IsKilling.rootSystem_root_apply]
            exact invForm_self_ne_zero (H.isNonZero_coe_root α)
          rw [hlen] at h4; rw [hpair] at h3
          exact mul_right_cancel₀ hnorm (h3.trans h4.symm)
        rw [h1]
        have hcor_eq : (IsKilling.rootSystem H).coroot β =
            -(IsKilling.rootSystem H).coroot γ' := by
          change (IsKilling.rootSystem H).coroot ((IsKilling.rootSystem H).reflectionPerm γ' γ') = _
          rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_self]
        rw [hcor_eq, map_neg, neg_neg]
      have hdom_shift : ∀ i ∈ b.support, ∃ n : ℕ,
          (IsKilling.rootSystem H).coroot' i (lam + weylVector (IsKilling.rootSystem H) b) =
            (n : K) + 1 := fun i hi ↦ by
        obtain ⟨n, hn⟩ := isDominantIntegral_iff.mp hdom i hi
        refine ⟨n, ?_⟩
        change (lam + weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot i) = _
        have hρ : (weylVector (IsKilling.rootSystem H) b) ((IsKilling.rootSystem H).coroot i) = 1 :=
          TauCeti.coroot'_weylVector (IsKilling.rootSystem H) b hi
        rw [LinearMap.add_apply, hn, hρ]
      obtain ⟨m, hm⟩ := TauCeti.exists_coroot'_eq_natCast_add_one_of_mem_posRoots hdom_shift hβpos
      have hsum_pos : (lam + weylVector (IsKilling.rootSystem H) b)
          ((IsKilling.rootSystem H).coroot β) = ((m + 1 : ℕ) : K) := by
        simpa [Nat.cast_add, Nat.cast_one] using hm
      rw [hcor_neg, hsum_pos, neg_smul, Nat.cast_smul_eq_nsmul K] at hγeq
      have hzero : γ + (m + 1) • (IsKilling.rootSystem H).root α = 0 := by
        rw [hγeq, neg_add_cancel]
      have hpos_mem : (m + 1) • (IsKilling.rootSystem H).root α ∈
          posRootCone (IsKilling.rootSystem H) b :=
        nsmul_mem (root_mem_posRootCone_of_mem_posRoots (IsKilling.rootSystem H) b hα) _
      have hm0 := eq_zero_of_add_eq_zero_of_mem_posRootCone (IsKilling.rootSystem H) b
        hpos_mem hγcone (by rwa [add_comm])
      rw [← Nat.cast_smul_eq_nsmul K] at hm0
      exact (IsKilling.rootSystem H).ne_zero α
        ((smul_eq_zero.mp hm0).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)))
    obtain ⟨a, ha⟩ := eq_smul_deformedVermaGenerator_of_weight b Lα μ
      (fun h ↦ by simpa [hγ0] using hwt h)
    have ha0 : a ≠ 0 := fun hz ↦ hv0 (by rw [ha, hz, zero_smul])
    have hgenN : deformedVermaGenerator b Lα μ ∈ N := by
      have : a⁻¹ • v ∈ N := by rw [← algebraMap_smul (Lα ⊗[K] U)]; exact N.smul_mem _ hvN
      rwa [ha, smul_smul, inv_mul_cancel₀ ha0, one_smul] at this
    rw [eq_top_iff, ← span_deformedVermaGenerator_eq_top b Lα μ,
      Submodule.span_singleton_le_iff_mem]
    exact hgenN

end HyperplaneFiber

end LieModule
