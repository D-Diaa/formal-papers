module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.WeylFrobenius
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Lie.HighestWeight.CentralCharacter.Isomorphism
public import TauCeti.LinearAlgebra.SymmetricAlgebra.BasisComparison
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Translation

/-!
# Soergel's Hyperplane-Glueing Theorem (`V₁ = V₂`) and Formal IFT at Regular & Wall Weights

For a finite-dimensional semisimple Lie algebra `L` with non-degenerate Killing form over an
algebraically closed field `K` of characteristic zero, a Cartan subalgebra `H`, and a base `b` of
`RS := LieAlgebra.IsKilling.rootSystem H` with Weyl group `W := RS.weylGroup`, let
`R := SymmetricAlgebra K H`, `RW := TauCeti.linearInvariants H`, and
`Rhat := MvPowerSeries (Fin (Module.finrank K H)) K`.

This module establishes:
1. **Power series embeddings**: `toMvPowerSeries B : R →ₐ[K] Rhat` and
   `embedAt B lam : R →ₐ[K] Rhat` (expanding around a weight `lam : Dual K H`), compatible with
   partial derivatives, Jacobians, and the linear Harish-Chandra projection `hcProjectionLinear b`.
2. **Soergel's hyperplane-glueing theorem (`V₁ = V₂`)**:
   - Polynomial version: `weylDiag : R ⊗[RW] R →ₐ[RW] (W → R)` is injective with range
     `weylGlueSubmodule b = {f | ∀ w, ∀ α ∈ Φ⁺, ι (coroot α) ∣ f w - f (s_α w)}`.
   - Completed version: `weylDiagHat B : R ⊗[RW] Rhat →ₐ[RW] (W → Rhat)` is injective with range
     `weylGlueSubmoduleHat b B`.
   - Wall version: `weylDiagHatWall B α : R^s ⊗[RW] Rhat → (W → Rhat)` is injective with range
     `{f ∈ weylGlueSubmoduleHat b B | ∀ w, f (w * s_α) = f w}`.
3. **Formal Inverse Function Theorem for Weyl invariants**:
   - At any regular weight `lam` (and in particular at the Weyl vector `ρ = weylVector RS b`),
     `exists_formalInverseEquiv_regular` produces basic invariants generating a topological
     `K`-algebra automorphism `Rhat ≃ₐ[K] Rhat`.
   - At any singular wall weight `ν` (`ν (coroot α₀) = 0`, `ν (coroot α) ≠ 0` for `α ≠ α₀`),
     `exists_formalInverseEquiv_wall` constructs an adapted basis `wallAdaptedBasis H α₀` and a
     `K`-algebra isomorphism `Rhat ≃ₐ[K] MvPowerSeries.evenCoordSubalgebra 0`.
-/

public section

open LieAlgebra Module SymmetricAlgebra TauCeti TauCeti.SymmetricAlgebra
open scoped Matrix TensorProduct

namespace LieModule

section PowerSeriesEmbed

variable {K : Type} {L : Type*} [Field K] [LieRing L] [LieAlgebra K L] {H : LieSubalgebra K L}

/-- The `K`-algebra embedding `S(H) →ₐ[K] MvPowerSeries (Fin (finrank K H)) K` induced by a
`K`-basis `B` of `H`, sending `ι K H (B i) ↦ MvPowerSeries.X i`. -/
noncomputable def toMvPowerSeries (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    SymmetricAlgebra K H →ₐ[K] MvPowerSeries (Fin (Module.finrank K H)) K :=
  SymmetricAlgebra.lift (B.constr K (MvPowerSeries.X (R := K)))

@[simp]
theorem toMvPowerSeries_ι_basis (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (i : Fin (Module.finrank K H)) :
    toMvPowerSeries B (ι K H (B i)) = MvPowerSeries.X i := by
  simp [toMvPowerSeries]

theorem toMvPowerSeries_ι (B : Module.Basis (Fin (Module.finrank K H)) K H) (h : H) :
    toMvPowerSeries B (ι K H h) =
      ∑ i : Fin (Module.finrank K H),
        MvPowerSeries.C (B.repr h i) * MvPowerSeries.X i := by
  have hexp : h = ∑ i : Fin (Module.finrank K H), B.repr h i • B i := (B.sum_repr h).symm
  conv_lhs => rw [hexp]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, toMvPowerSeries_ι_basis, Algebra.smul_def,
    MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

theorem toMvPowerSeries_injective (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    Function.Injective (toMvPowerSeries B) := by
  have hfac : toMvPowerSeries B =
      (MvPolynomial.coeToMvPowerSeries.algHom K (σ := Fin (Module.finrank K H))).comp
        (SymmetricAlgebra.equivMvPolynomial B).toAlgHom := by
    apply SymmetricAlgebra.algHom_ext
    apply B.ext
    intro i
    simp [toMvPowerSeries, SymmetricAlgebra.equivMvPolynomial_ι]
  rw [hfac, AlgHom.coe_comp]
  refine Function.Injective.comp ?_ (SymmetricAlgebra.equivMvPolynomial B).injective
  intro p q hpq
  apply MvPolynomial.ext
  intro e
  have h := congrArg (MvPowerSeries.coeff e) hpq
  simpa using h

@[simp]
theorem constantCoeff_toMvPowerSeries (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (p : SymmetricAlgebra K H) :
    MvPowerSeries.constantCoeff (toMvPowerSeries B p) = SymmetricAlgebra.algebraMapInv p := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C,
      AlgHom.commutes]
  | ι h =>
    simp [toMvPowerSeries_ι, map_sum, MvPowerSeries.constantCoeff_X,
      SymmetricAlgebra.algebraMapInv_ι]
  | mul p q hp hq => simp [map_mul, hp, hq]
  | add p q hp hq => simp [map_add, hp, hq]

theorem pderiv_toMvPowerSeries (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (j : Fin (Module.finrank K H)) (p : SymmetricAlgebra K H) :
    MvPowerSeries.pderiv j (toMvPowerSeries B p) =
      toMvPowerSeries B (pderiv (B.coord j) p) := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.pderiv_C,
      Derivation.map_algebraMap, map_zero]
  | ι h =>
    rw [toMvPowerSeries_ι, pderiv_ι, AlgHom.commutes, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, map_sum, Finset.sum_eq_single j]
    · rw [Derivation.leibniz, MvPowerSeries.pderiv_C, smul_zero, add_zero,
        MvPowerSeries.pderiv_X_self, smul_eq_mul, mul_one]; rfl
    · intro k _ hkj
      rw [Derivation.leibniz, MvPowerSeries.pderiv_C, smul_zero, add_zero,
        MvPowerSeries.pderiv_X_of_ne hkj, smul_zero]
    · simp
  | mul p q hp hq =>
    simp [map_mul, hp, hq]
  | add p q hp hq =>
    simp [map_add, hp, hq]

/-- Expanding elements of `SymmetricAlgebra K H` as formal power series around a weight
`lam : Dual K H`, via `p ↦ toMvPowerSeries B (translation lam p)`. -/
noncomputable def embedAt (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) :
    SymmetricAlgebra K H →ₐ[K] MvPowerSeries (Fin (Module.finrank K H)) K :=
  (toMvPowerSeries B).comp (SymmetricAlgebra.translation lam).toAlgHom

theorem embedAt_zero (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    embedAt B (0 : Dual K H) = toMvPowerSeries B := by
  ext p
  simp [embedAt]

@[simp]
theorem embedAt_ι (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) (h : H) :
    embedAt B lam (ι K H h) =
      toMvPowerSeries B (ι K H h) + MvPowerSeries.C (lam h) := by
  simp only [embedAt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, SymmetricAlgebra.translation_ι,
    map_add, AlgHom.commutes, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self,
    RingHom.id_apply]

@[simp]
theorem constantCoeff_embedAt (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) (p : SymmetricAlgebra K H) :
    MvPowerSeries.constantCoeff (embedAt B lam p) = SymmetricAlgebra.lift lam p := by
  induction p using SymmetricAlgebra.induction with
  | algebraMap r =>
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.constantCoeff_C,
      AlgHom.commutes]
  | ι h =>
    simp [embedAt_ι, toMvPowerSeries_ι, map_sum, MvPowerSeries.constantCoeff_X]
  | mul p q hp hq => simp [map_mul, hp, hq]
  | add p q hp hq => simp [map_add, hp, hq]

theorem pderiv_embedAt (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) (j : Fin (Module.finrank K H)) (p : SymmetricAlgebra K H) :
    MvPowerSeries.pderiv j (embedAt B lam p) =
      embedAt B lam (pderiv (B.coord j) p) := by
  have hcomm : pderiv (B.coord j) (SymmetricAlgebra.translation lam p) =
      SymmetricAlgebra.translation lam (pderiv (B.coord j) p) := by
    induction p using SymmetricAlgebra.induction with
    | algebraMap r => simp
    | ι h => simp [SymmetricAlgebra.translation_ι, pderiv_ι]
    | mul p q hp hq => simp [map_mul, hp, hq]
    | add p q hp hq => simp [map_add, hp, hq]
  rw [embedAt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, pderiv_toMvPowerSeries, hcomm]; rfl

theorem det_pderiv_embedAt (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H) (f : Fin (Module.finrank K H) → SymmetricAlgebra K H) :
    (Matrix.of fun i j ↦ MvPowerSeries.pderiv j (embedAt B lam (f i))).det =
      embedAt B lam (jacobian B f) := by
  rw [jacobian_def]
  change _ = (embedAt B lam).toRingHom (jacobianMatrix B f).det
  rw [RingHom.map_det]
  congr 1
  exact Matrix.ext fun i j ↦ by
    rw [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, jacobianMatrix_apply]
    exact pderiv_embedAt B lam j (f i)

/-- Expanding `hcProjectionLinear b z` around the Weyl vector `ρ` agrees with expanding
`hcProjection b z` around `0`. -/
theorem embedAt_weylVector_hcProjectionLinear [CharZero K] [IsAlgClosed K]
    [LieAlgebra.IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
    (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (z : Subalgebra.center K (UniversalEnvelopingAlgebra K L)) :
    embedAt B (weylVector (IsKilling.rootSystem H) b) (hcProjectionLinear b z) =
      toMvPowerSeries B (hcProjection b z) := by
  rw [embedAt, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hcProjectionLinear_apply,
    SymmetricAlgebra.translation_translation, neg_add_cancel, SymmetricAlgebra.translation_zero]
  rfl

end PowerSeriesEmbed

variable {K : Type} {L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-! ### 2. Soergel's Hyperplane-Glueing Theorem (`V₁ = V₂`) -/

section HyperplaneGlueing

/-- The `RW`-algebra homomorphism `R ⊗[RW] R →ₐ[RW] (W → R)` sending
`p ⊗ₜ q ↦ (fun w ↦ weylAct H w p * q)`. -/
noncomputable def weylDiag (H : LieSubalgebra K L) [H.IsCartanSubalgebra] :
    SymmetricAlgebra K H ⊗[linearInvariants H] SymmetricAlgebra K H →ₐ[linearInvariants H]
      ((IsKilling.rootSystem H).weylGroup → SymmetricAlgebra K H) :=
  Algebra.TensorProduct.lift
    { toFun p w := weylAct H w p
      map_one' := by ext w; simp
      map_mul' p q := by ext w; simp [map_mul]
      map_zero' := by ext w; simp
      map_add' p q := by ext w; simp [map_add]
      commutes' a := by
        ext w
        change weylAct H w (a : SymmetricAlgebra K H) = (a : SymmetricAlgebra K H)
        exact weylAct_of_mem_linearInvariants a.2 w }
    { toFun q _ := q
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
    (fun _ _ ↦ by ext w; exact mul_comm _ _)

@[simp]
theorem weylDiag_tmul (p q : SymmetricAlgebra K H)
    (w : (IsKilling.rootSystem H).weylGroup) :
    weylDiag H (p ⊗ₜ[linearInvariants H] q) w = weylAct H w p * q :=
  (rfl)

/-- The hyperplane-glueing submodule `V₂ ⊆ (W → R)`: tuples `f : W → R` such that
`ι (coroot α) ∣ f w - f (s_α * w)` for all `w ∈ W` and all positive roots `α`. -/
noncomputable def weylGlueSubmodule (b : (IsKilling.rootSystem H).Base) :
    Submodule (linearInvariants H)
      ((IsKilling.rootSystem H).weylGroup → SymmetricAlgebra K H) where
  carrier := {f | ∀ (w : (IsKilling.rootSystem H).weylGroup) (α : H.root),
    α ∈ posRootsFinset (IsKilling.rootSystem H) b →
      ι K H ((IsKilling.rootSystem H).coroot α) ∣
        f w - f (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α * w)}
  add_mem' {f g} hf hg w α hα := by
    change ι K H _ ∣ (f w + g w) - (f _ + g _)
    rw [add_sub_add_comm]; exact dvd_add (hf w α hα) (hg w α hα)
  zero_mem' w α _ := by simp
  smul_mem' a {f} hf w α hα := by
    change ι K H _ ∣ (a : SymmetricAlgebra K H) * f w - (a : SymmetricAlgebra K H) * f _
    rw [← mul_sub]; exact dvd_mul_of_dvd_right (hf w α hα) _

/-- **Soergel's hyperplane-glueing theorem (`V₁ = V₂`, polynomial version)**:
`weylDiag H : R ⊗[RW] R →ₐ[RW] (W → R)` is injective and its range equals
`weylGlueSubmodule b`. -/
theorem weylDiag_injective_and_range_eq (b : (IsKilling.rootSystem H).Base) :
    Function.Injective (weylDiag H) ∧
      LinearMap.range (weylDiag H).toLinearMap = weylGlueSubmodule b := by
  classical
  have _ : Finite (IsKilling.rootSystem H).weylGroup :=
    Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective
  let RS := IsKilling.rootSystem H
  let _ : Fintype RS.weylGroup := Fintype.ofFinite RS.weylGroup
  let R := SymmetricAlgebra K H
  let RW := linearInvariants H
  obtain ⟨e, _, deg, he_hom, _, hdeg_sum⟩ := exists_homogeneous_basis_weylCoinvariant b
  obtain ⟨c, hc0, hMdet⟩ := exists_det_weylAct_basis_eq b e deg he_hom hdeg_sum
  let M : Matrix RS.weylGroup RS.weylGroup R := Matrix.of fun w j ↦ weylAct H w (e j)
  have hMdet_ne : M.det ≠ 0 := by
    rw [hMdet]
    exact mul_ne_zero ((map_ne_zero_iff (algebraMap K R) (algebraMap K R).injective).mpr hc0)
      (pow_ne_zero _ (weylDiscriminant_ne_zero b))
  have hexp_tensor (x : R ⊗[RW] R) :
      ∃ q : RS.weylGroup → R, x = ∑ j : RS.weylGroup, e j ⊗ₜ[RW] q j := by
    induction x using TensorProduct.inductionOn with
    | tmul p r =>
      refine ⟨fun j ↦ (e.repr p j : R) * r, ?_⟩
      have hp : p = ∑ j : RS.weylGroup, e.repr p j • e j := (e.sum_repr p).symm
      conv_lhs => rw [hp, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.smul_tmul]; rfl
    | add x y hx hy =>
      obtain ⟨qx, rfl⟩ := hx; obtain ⟨qy, rfl⟩ := hy
      exact ⟨qx + qy, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  have hdiag_sum (q : RS.weylGroup → R) :
      weylDiag H (∑ j : RS.weylGroup, e j ⊗ₜ[RW] q j) = M *ᵥ q := by
    ext w
    rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weylDiag_tmul]; rfl
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    obtain ⟨q, hq⟩ := hexp_tensor (x - y)
    have hMq : M *ᵥ q = 0 := by rw [← hdiag_sum, ← hq, map_sub, hxy, sub_self]
    have hdetq : M.det • q = 0 := by
      have h1 := congrArg (M.adjugate *ᵥ ·) hMq
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    have hq0 : q = 0 := funext fun j ↦ (mul_eq_zero.mp (congrFun hdetq j)).resolve_left hMdet_ne
    rw [hq, hq0]; simp
  · ext f
    constructor
    · rintro ⟨x, rfl⟩ w α _
      obtain ⟨q, rfl⟩ := hexp_tensor x
      rw [AlgHom.toLinearMap_apply, hdiag_sum]
      change ι K H (RS.coroot α) ∣
        (∑ j, weylAct H w (e j) * q j) -
        (∑ j, weylAct H (RootPairing.weylGroup.ofIdx RS α * w) (e j) * q j)
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j _ ↦ ?_
      rw [weylAct_mul, ← sub_mul]
      exact dvd_mul_of_dvd_left (ι_coroot_dvd_sub_weylAct_ofIdx α (weylAct H w (e j))) (q j)
    · intro hf
      have hdvd_col (j : RS.weylGroup) : M.det ∣ (M.adjugate *ᵥ f) j := by
        rw [hMdet, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
        have hΔdvd : weylDiscriminant b ^ (Nat.card RS.weylGroup / 2) ∣ (M.updateCol j f).det := by
          rw [weylDiscriminant_def, ← Finset.prod_pow]
          refine MvPowerSeries.prod_prime_pow_dvd (posRootsFinset RS b)
            (fun α ↦ ι K H (RS.coroot α)) (fun _ ↦ Nat.card RS.weylGroup / 2)
            (M.updateCol j f).det
            (fun α _ ↦ SymmetricAlgebra.prime_ι (coroot_ne_zero α))
            (fun α hα β hβ hne hdvd ↦ by
              rw [SymmetricAlgebra.ι_dvd_ι_iff] at hdvd
              obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.mp hdvd
              exact coroot_not_smul_of_ne_posRoots b hα hβ hne k hk.symm)
            (fun α hα ↦ ?_)
          refine pow_card_div_two_dvd_det_of_involution (M.updateCol j f)
            (RootPairing.weylGroup.ofIdx_mul_self RS α) (weylGroup_ofIdx_ne_one α) fun u k ↦ ?_
          by_cases hkj : k = j
          · subst hkj
            simp only [Matrix.updateCol_self]
            exact hf u α hα
          · simp only [Matrix.updateCol_ne hkj, M, Matrix.of_apply]
            rw [weylAct_mul]
            exact ι_coroot_dvd_sub_weylAct_ofIdx α (weylAct H u (e k))
        obtain ⟨r, hr⟩ := hΔdvd
        refine ⟨algebraMap K R c⁻¹ * r, ?_⟩
        have hcc : algebraMap K R c * algebraMap K R c⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
        calc (M.updateCol j f).det
            = weylDiscriminant b ^ (Nat.card RS.weylGroup / 2) * r := hr
          _ = (algebraMap K R c * algebraMap K R c⁻¹) *
                (weylDiscriminant b ^ (Nat.card RS.weylGroup / 2) * r) := by rw [hcc, one_mul]
          _ = algebraMap K R c * weylDiscriminant b ^ (Nat.card RS.weylGroup / 2) *
                (algebraMap K R c⁻¹ * r) := by ring
      choose q hq using hdvd_col
      refine ⟨∑ j : RS.weylGroup, e j ⊗ₜ[RW] q j, ?_⟩
      rw [AlgHom.toLinearMap_apply, hdiag_sum]
      ext w
      apply mul_left_cancel₀ hMdet_ne
      have h1 : M.det * (M *ᵥ q) w = (M *ᵥ (M.det • q)) w := by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have h2 : M.det • q = M.adjugate *ᵥ f := funext fun j ↦ (hq j).symm
      rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- The `RW`-algebra structure on `Rhat = MvPowerSeries (Fin (finrank K H)) K` via
`toMvPowerSeries B`. -/
@[instance_reducible]
noncomputable def mvPowerSeriesAlgInvariants
    (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    Algebra (linearInvariants H) (MvPowerSeries (Fin (Module.finrank K H)) K) :=
  ((toMvPowerSeries B).toRingHom.comp (Subalgebra.val (linearInvariants H)).toRingHom).toAlgebra

/-- The completed diagonal map `R ⊗[RW] Rhat →ₐ[RW] (W → Rhat)` sending
`p ⊗ₜ g ↦ (fun w ↦ toMvPowerSeries B (weylAct H w p) * g)`. -/
noncomputable def weylDiagHat (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    let _ := mvPowerSeriesAlgInvariants B
    SymmetricAlgebra K H ⊗[linearInvariants H] MvPowerSeries (Fin (Module.finrank K H)) K →ₐ[
      linearInvariants H]
      ((IsKilling.rootSystem H).weylGroup → MvPowerSeries (Fin (Module.finrank K H)) K) :=
  let _ := mvPowerSeriesAlgInvariants B
  Algebra.TensorProduct.lift
    { toFun p w := toMvPowerSeries B (weylAct H w p)
      map_one' := by ext w; simp
      map_mul' p q := by ext w; simp [map_mul]
      map_zero' := by ext w; simp
      map_add' p q := by ext w; simp [map_add]
      commutes' a := funext fun w ↦ by
        change toMvPowerSeries B (weylAct H w (a : SymmetricAlgebra K H)) =
          toMvPowerSeries B (a : SymmetricAlgebra K H)
        rw [weylAct_of_mem_linearInvariants a.2 w] }
    { toFun g _ := g
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
    (fun _ _ ↦ funext fun w ↦ mul_comm _ _)

/-- The completed hyperplane-glueing submodule `V₂_hat ⊆ (W → Rhat)`. -/
noncomputable def weylGlueSubmoduleHat (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    let _ := mvPowerSeriesAlgInvariants B
    Submodule (linearInvariants H)
      ((IsKilling.rootSystem H).weylGroup → MvPowerSeries (Fin (Module.finrank K H)) K) :=
  let _ := mvPowerSeriesAlgInvariants B
  { carrier := {f | ∀ (w : (IsKilling.rootSystem H).weylGroup) (α : H.root),
      α ∈ posRootsFinset (IsKilling.rootSystem H) b →
        toMvPowerSeries B (ι K H ((IsKilling.rootSystem H).coroot α)) ∣
          f w - f (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α * w)}
    add_mem' {f g} hf hg w α hα := by
      change toMvPowerSeries B _ ∣ (f w + g w) - (f _ + g _)
      rw [add_sub_add_comm]; exact dvd_add (hf w α hα) (hg w α hα)
    zero_mem' w α _ := by simp
    smul_mem' a {f} hf w α hα := by
      change toMvPowerSeries B _ ∣
        toMvPowerSeries B (a : SymmetricAlgebra K H) * f w -
          toMvPowerSeries B (a : SymmetricAlgebra K H) * f _
      rw [← mul_sub]; exact dvd_mul_of_dvd_right (hf w α hα) _ }

/-- **Soergel's hyperplane-glueing theorem (`V₁ = V₂`, completed version)**:
`weylDiagHat B : R ⊗[RW] Rhat →ₐ[RW] (W → Rhat)` is injective and its range equals
`weylGlueSubmoduleHat b B`. -/
theorem weylDiagHat_injective_and_range_eq (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    let _ := mvPowerSeriesAlgInvariants B
    Function.Injective (weylDiagHat B) ∧
      LinearMap.range (weylDiagHat B).toLinearMap = weylGlueSubmoduleHat b B := by
  classical
  have _ : Finite (IsKilling.rootSystem H).weylGroup :=
    Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective
  let RS := IsKilling.rootSystem H
  let _ : Fintype RS.weylGroup := Fintype.ofFinite RS.weylGroup
  let R := SymmetricAlgebra K H
  let RW := linearInvariants H
  let Rhat := MvPowerSeries (Fin (Module.finrank K H)) K
  let _ := mvPowerSeriesAlgInvariants B
  obtain ⟨e, _, deg, he_hom, _, hdeg_sum⟩ := exists_homogeneous_basis_weylCoinvariant b
  obtain ⟨c, hc0, hMdet⟩ := exists_det_weylAct_basis_eq b e deg he_hom hdeg_sum
  let M : Matrix RS.weylGroup RS.weylGroup R := Matrix.of fun w j ↦ weylAct H w (e j)
  let Mhat : Matrix RS.weylGroup RS.weylGroup Rhat := (toMvPowerSeries B).toRingHom.mapMatrix M
  have hMhat_det : Mhat.det =
      MvPowerSeries.C c * (toMvPowerSeries B (weylDiscriminant b)) ^
        (Nat.card RS.weylGroup / 2) := by
    have hmap := RingHom.map_det (toMvPowerSeries B).toRingHom M
    change ((toMvPowerSeries B).toRingHom.mapMatrix M).det = _
    rw [← hmap, hMdet]
    change toMvPowerSeries B (algebraMap K R c * weylDiscriminant b ^ _) = _
    rw [map_mul, map_pow, AlgHom.commutes, MvPowerSeries.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
  have hΔhat_ne : toMvPowerSeries B (weylDiscriminant b) ≠ 0 :=
    (map_ne_zero_iff (toMvPowerSeries B) (toMvPowerSeries_injective B)).mpr
      (weylDiscriminant_ne_zero b)
  have hCc_ne : (MvPowerSeries.C c : Rhat) ≠ 0 := fun h ↦
    hc0 (by simpa using congrArg MvPowerSeries.constantCoeff h)
  have hMhat_det_ne : Mhat.det ≠ 0 := by
    rw [hMhat_det]
    exact mul_ne_zero hCc_ne (pow_ne_zero _ hΔhat_ne)
  have hprime_coroot (α : H.root) :
      Prime (toMvPowerSeries B (ι K H (RS.coroot α))) := by
    rw [toMvPowerSeries_ι]
    refine MvPowerSeries.prime_linearForm fun h0 ↦ coroot_ne_zero α ?_
    exact B.repr.injective (Finsupp.ext fun i ↦ by
      rw [map_zero, Finsupp.zero_apply]; exact congrFun h0 i)
  have hexp_tensor (x : R ⊗[RW] Rhat) :
      ∃ q : RS.weylGroup → Rhat, x = ∑ j : RS.weylGroup, e j ⊗ₜ[RW] q j := by
    induction x using TensorProduct.inductionOn with
    | tmul p g =>
      refine ⟨fun j ↦ toMvPowerSeries B (e.repr p j : R) * g, ?_⟩
      have hp : p = ∑ j : RS.weylGroup, e.repr p j • e j := (e.sum_repr p).symm
      conv_lhs => rw [hp, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [TensorProduct.smul_tmul]; rfl
    | add x y hx hy =>
      obtain ⟨qx, rfl⟩ := hx; obtain ⟨qy, rfl⟩ := hy
      exact ⟨qx + qy, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  have hdiag_sum (q : RS.weylGroup → Rhat) :
      weylDiagHat B (∑ j : RS.weylGroup, e j ⊗ₜ[RW] q j) = Mhat *ᵥ q := by
    funext w
    rw [map_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rfl
  constructor
  · intro x y hxy
    apply sub_eq_zero.mp
    obtain ⟨q, hq⟩ := hexp_tensor (x - y)
    have hMq : Mhat *ᵥ q = 0 := by rw [← hdiag_sum, ← hq, map_sub, hxy, sub_self]
    have hdetq : Mhat.det • q = 0 := by
      have h1 := congrArg (Mhat.adjugate *ᵥ ·) hMq
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact h1
    have hq0 : q = 0 := funext fun j ↦ (mul_eq_zero.mp (congrFun hdetq j)).resolve_left hMhat_det_ne
    rw [hq, hq0]; simp
  · ext f
    constructor
    · rintro ⟨x, rfl⟩ w α _
      obtain ⟨q, rfl⟩ := hexp_tensor x
      rw [AlgHom.toLinearMap_apply, hdiag_sum]
      change toMvPowerSeries B (ι K H (RS.coroot α)) ∣
        (∑ j, toMvPowerSeries B (weylAct H w (e j)) * q j) -
        (∑ j, toMvPowerSeries B (weylAct H (RootPairing.weylGroup.ofIdx RS α * w) (e j)) * q j)
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j _ ↦ ?_
      rw [weylAct_mul, ← sub_mul, ← map_sub]
      exact dvd_mul_of_dvd_left
        (map_dvd (toMvPowerSeries B) (ι_coroot_dvd_sub_weylAct_ofIdx α (weylAct H w (e j)))) (q j)
    · intro hf
      have hdvd_col (j : RS.weylGroup) : Mhat.det ∣ (Mhat.adjugate *ᵥ f) j := by
        rw [hMhat_det, ← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply]
        have hΔdvd : (toMvPowerSeries B (weylDiscriminant b)) ^ (Nat.card RS.weylGroup / 2) ∣
            (Mhat.updateCol j f).det := by
          rw [weylDiscriminant_def, map_prod, ← Finset.prod_pow]
          have _ : IsDomain Rhat := NoZeroDivisors.to_isDomain Rhat
          refine MvPowerSeries.prod_prime_pow_dvd (posRootsFinset RS b)
            (fun α ↦ toMvPowerSeries B (ι K H (RS.coroot α))) (fun _ ↦ Nat.card RS.weylGroup / 2)
            (Mhat.updateCol j f).det (fun α _ ↦ hprime_coroot α)
            (fun α hα β hβ hne hdvd ↦ ?_) (fun α hα ↦ ?_)
          · rw [toMvPowerSeries_ι, toMvPowerSeries_ι,
              MvPowerSeries.linearForm_dvd_linearForm_iff] at hdvd
            obtain ⟨k, hk⟩ := hdvd
            refine coroot_not_smul_of_ne_posRoots b hα hβ hne k ?_
            exact B.repr.injective (Finsupp.ext fun i ↦ by
              rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
              exact congrFun hk i)
          · refine pow_card_div_two_dvd_det_of_involution (Mhat.updateCol j f)
              (RootPairing.weylGroup.ofIdx_mul_self RS α) (weylGroup_ofIdx_ne_one α) fun u k ↦ ?_
            by_cases hkj : k = j
            · subst hkj
              simp only [Matrix.updateCol_self]
              exact hf u α hα
            · simp only [Matrix.updateCol_ne hkj, Mhat, M, RingHom.mapMatrix_apply,
                Matrix.map_apply, Matrix.of_apply]
              change toMvPowerSeries B (ι K H (RS.coroot α)) ∣
                toMvPowerSeries B (weylAct H u (e k)) -
                  toMvPowerSeries B (weylAct H (RootPairing.weylGroup.ofIdx RS α * u) (e k))
              rw [← map_sub, weylAct_mul]
              exact map_dvd (toMvPowerSeries B)
                (ι_coroot_dvd_sub_weylAct_ofIdx α (weylAct H u (e k)))
        obtain ⟨r, hr⟩ := hΔdvd
        refine ⟨MvPowerSeries.C c⁻¹ * r, ?_⟩
        have hcc : (MvPowerSeries.C c : Rhat) * MvPowerSeries.C c⁻¹ = 1 := by
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
        calc (Mhat.updateCol j f).det
            = (toMvPowerSeries B (weylDiscriminant b)) ^ (Nat.card RS.weylGroup / 2) * r := hr
          _ = (MvPowerSeries.C c * MvPowerSeries.C c⁻¹) *
                ((toMvPowerSeries B (weylDiscriminant b)) ^ (Nat.card RS.weylGroup / 2) * r) := by
              rw [hcc, one_mul]
          _ = MvPowerSeries.C c *
                (toMvPowerSeries B (weylDiscriminant b)) ^ (Nat.card RS.weylGroup / 2) *
                (MvPowerSeries.C c⁻¹ * r) := by ring
      choose q hq using hdvd_col
      refine ⟨∑ j : RS.weylGroup, e j ⊗ₜ[RW] q j, ?_⟩
      rw [AlgHom.toLinearMap_apply, hdiag_sum]
      funext w
      apply mul_left_cancel₀ hMhat_det_ne
      have h1 : Mhat.det * (Mhat *ᵥ q) w = (Mhat *ᵥ (Mhat.det • q)) w := by
        rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
      have h2 : Mhat.det • q = Mhat.adjugate *ᵥ f := funext fun j ↦ (hq j).symm
      rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- The `s`-invariant subalgebra `R^s` of `SymmetricAlgebra K H` for a root `α`. -/
noncomputable def weylWallInvariants (H : LieSubalgebra K L) [H.IsCartanSubalgebra] (α : H.root) :
    Subalgebra K (SymmetricAlgebra K H) where
  carrier := {p | weylAct H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) p = p}
  mul_mem' {a b} ha hb := by change weylAct H _ (a * b) = a * b; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by change weylAct H _ (a + b) = a + b; rw [map_add, ha, hb]
  algebraMap_mem' r := by
    change weylAct H _ (algebraMap K _ r) = algebraMap K _ r; exact AlgEquiv.commutes _ r

@[simp]
theorem mem_weylWallInvariants (α : H.root) (p : SymmetricAlgebra K H) :
    p ∈ weylWallInvariants H α ↔
      weylAct H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) p = p :=
  Iff.rfl

/-- The `RW`-algebra structure on `weylWallInvariants H α` (since `RW ⊆ R^s`). -/
@[instance_reducible]
noncomputable def weylWallInvariantsAlgInvariants (α : H.root) :
    Algebra (linearInvariants H) (weylWallInvariants H α) :=
  RingHom.toAlgebra
    { toFun a := ⟨(a : SymmetricAlgebra K H), weylAct_of_mem_linearInvariants a.2 _⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }

/-- The wall diagonal map `R^s ⊗[RW] Rhat →ₗ[RW] (W → Rhat)` obtained by restricting
`weylDiagHat B` to `R^s ⊗[RW] Rhat`. -/
noncomputable def weylDiagHatWall (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) :
    let _ := mvPowerSeriesAlgInvariants B
    let _ := weylWallInvariantsAlgInvariants (H := H) α
    weylWallInvariants H α ⊗[linearInvariants H] MvPowerSeries (Fin (Module.finrank K H)) K →ₗ[
      linearInvariants H]
      ((IsKilling.rootSystem H).weylGroup → MvPowerSeries (Fin (Module.finrank K H)) K) :=
  let _ := mvPowerSeriesAlgInvariants B
  let _ := weylWallInvariantsAlgInvariants (H := H) α
  let inc : weylWallInvariants H α →ₗ[linearInvariants H] SymmetricAlgebra K H :=
    { toFun a := a.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  (weylDiagHat B).toLinearMap.comp (TensorProduct.map inc LinearMap.id)

/-- Equivariance of `weylDiagHat` under the `s_α`-action on the first tensor factor. -/
private lemma weylDiagHat_map_weylAct (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (α : H.root) :
    let _ := mvPowerSeriesAlgInvariants B
    let s := RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α
    let σR : SymmetricAlgebra K H →ₗ[linearInvariants H] SymmetricAlgebra K H :=
      { toFun := weylAct H s
        map_add' := map_add _
        map_smul' a p := by
          simp only [RingHom.id_apply]
          rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul, map_mul,
            weylAct_of_mem_linearInvariants a.2] }
    ∀ (z : SymmetricAlgebra K H ⊗[linearInvariants H] MvPowerSeries (Fin (Module.finrank K H)) K)
      (w : (IsKilling.rootSystem H).weylGroup),
      weylDiagHat B (TensorProduct.map σR LinearMap.id z) w = weylDiagHat B z (w * s) := by
  intro _ s σR z
  induction z using TensorProduct.inductionOn with
  | tmul p g =>
    intro w
    change toMvPowerSeries B (weylAct H w (weylAct H s p)) * g =
      toMvPowerSeries B (weylAct H (w * s) p) * g
    rw [weylAct_mul]
  | add x y hx hy => intro w; simp [map_add, hx w, hy w]

/-- **Completed wall glueing theorem**: `weylDiagHatWall B α` is injective, and its range is the
set of `f ∈ weylGlueSubmoduleHat b B` satisfying `∀ w, f (w * s_α) = f w`. -/
theorem weylDiagHatWall_injective_and_range_eq (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) (α : H.root) :
    let _ := mvPowerSeriesAlgInvariants B
    let _ := weylWallInvariantsAlgInvariants (H := H) α
    Function.Injective (weylDiagHatWall B α) ∧
      ∀ f : (IsKilling.rootSystem H).weylGroup → MvPowerSeries (Fin (Module.finrank K H)) K,
        f ∈ LinearMap.range (weylDiagHatWall B α) ↔
          f ∈ weylGlueSubmoduleHat b B ∧
            ∀ w, f (w * RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) = f w := by
  let RS := IsKilling.rootSystem H
  let R := SymmetricAlgebra K H
  let RW := linearInvariants H
  let Rs := weylWallInvariants H α
  let Rhat := MvPowerSeries (Fin (Module.finrank K H)) K
  let _ := mvPowerSeriesAlgInvariants B
  let _ := weylWallInvariantsAlgInvariants (H := H) α
  let s := RootPairing.weylGroup.ofIdx RS α
  let inc : Rs →ₗ[RW] R :=
    { toFun a := a.1
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let σR : R →ₗ[RW] R :=
    { toFun := weylAct H s
      map_add' := map_add _
      map_smul' a p := by
        simp only [RingHom.id_apply]
        rw [Subalgebra.smul_def, smul_eq_mul, Subalgebra.smul_def, smul_eq_mul, map_mul,
          weylAct_of_mem_linearInvariants a.2] }
  let avg : R →ₗ[RW] Rs :=
    { toFun p := ⟨(2 : K)⁻¹ • (p + weylAct H s p), by
        change weylAct H s ((2 : K)⁻¹ • (p + weylAct H s p)) = _
        rw [map_smul, map_add, ← weylAct_mul, RootPairing.weylGroup.ofIdx_mul_self,
          weylAct_one, add_comm]⟩
      map_add' p q := Subtype.ext <| by
        change (2 : K)⁻¹ • (p + q + weylAct H s (p + q)) =
          (2 : K)⁻¹ • (p + weylAct H s p) + (2 : K)⁻¹ • (q + weylAct H s q)
        rw [map_add, ← smul_add]; congr 1; abel
      map_smul' a p := Subtype.ext <| by
        change (2 : K)⁻¹ • ((a : R) * p + weylAct H s ((a : R) * p)) =
          (a : R) * ((2 : K)⁻¹ • (p + weylAct H s p))
        rw [map_mul, weylAct_of_mem_linearInvariants a.2, ← mul_add, mul_smul_comm] }
  have hret : avg.comp inc = LinearMap.id := by
    ext ⟨p, hp⟩
    change (2 : K)⁻¹ • (p + weylAct H s p) = p
    have hp' : weylAct H s p = p := hp
    rw [hp', ← two_smul K, inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)]
  have hinc_inj : Function.Injective (TensorProduct.map inc (LinearMap.id : Rhat →ₗ[RW] Rhat)) := by
    refine Function.LeftInverse.injective
      (g := TensorProduct.map avg (LinearMap.id : Rhat →ₗ[RW] Rhat)) fun x ↦ ?_
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, hret, LinearMap.comp_id,
      TensorProduct.map_id, LinearMap.id_apply]
  obtain ⟨hinj_hat, hrange_hat⟩ := weylDiagHat_injective_and_range_eq b B
  constructor
  · exact hinj_hat.comp hinc_inj
  · intro f
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨?_, fun w ↦ ?_⟩
      · rw [← hrange_hat]; exact ⟨TensorProduct.map inc LinearMap.id x, rfl⟩
      · have hfix : TensorProduct.map σR LinearMap.id (TensorProduct.map inc LinearMap.id x) =
            TensorProduct.map inc LinearMap.id x := by
          rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id]
          have hσinc : σR.comp inc = inc := LinearMap.ext fun a ↦ a.2
          rw [hσinc]
        have heq := weylDiagHat_map_weylAct B α (TensorProduct.map inc LinearMap.id x) w
        rw [hfix] at heq
        exact heq.symm
    · rintro ⟨hf_glue, hf_wall⟩
      rw [← hrange_hat] at hf_glue
      obtain ⟨z, hz⟩ := hf_glue
      have hfix : TensorProduct.map σR LinearMap.id z = z := by
        apply hinj_hat; ext w
        rw [weylDiagHat_map_weylAct B α z w, ← AlgHom.toLinearMap_apply, hz, hf_wall w]
      have havg_inc : TensorProduct.map inc LinearMap.id (TensorProduct.map avg LinearMap.id z) =
          z := by
        let half : RW := algebraMap K RW (2 : K)⁻¹
        have hcomp : inc.comp avg = half • (LinearMap.id + σR : R →ₗ[RW] R) := by
          ext p
          change (2 : K)⁻¹ • (p + weylAct H s p) =
            (algebraMap K R (2 : K)⁻¹) * (p + weylAct H s p)
          rw [Algebra.smul_def]
        have htwo_half : (2 : RW) * half = 1 := by
          change algebraMap K RW (2 : K) * algebraMap K RW (2 : K)⁻¹ = 1
          rw [← map_mul, mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), map_one]
        have hrT : ∀ f : R →ₗ[RW] R,
            TensorProduct.map f (LinearMap.id : Rhat →ₗ[RW] Rhat) = f.rTensor Rhat := fun _ ↦ rfl
        have hfix' : σR.rTensor Rhat z = z := hfix
        have hzz : ∀ y : R ⊗[RW] Rhat, half • (y + y) = y := fun y ↦ by
          rw [smul_add, ← add_smul, ← two_mul, htwo_half, one_smul]
        rw [← LinearMap.comp_apply, ← TensorProduct.map_comp, LinearMap.comp_id, hrT, hcomp,
          LinearMap.rTensor_smul, LinearMap.rTensor_add, LinearMap.rTensor_id,
          LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, hfix']
        exact hzz z
      exact ⟨TensorProduct.map avg LinearMap.id z, by
        change weylDiagHat B (TensorProduct.map inc LinearMap.id
          (TensorProduct.map avg LinearMap.id z)) = f
        rw [havg_inc]; exact hz⟩

end HyperplaneGlueing

/-! ### 3. Formal Inverse Function Theorem for Weyl Invariants at Regular Weights -/

section FormalIFTRegular

/-- **Formal IFT for Weyl invariants at any regular weight `lam`** (`lam (coroot α) ≠ 0` for all
positive roots `α`): there exist basic invariants `f` generating `linearInvariants H` and a
`K`-algebra automorphism `Φ : Rhat ≃ₐ[K] Rhat` with
`Φ (X i) = embedAt B lam (f i) - C (lift lam (f i))`. -/
theorem exists_formalInverseEquiv_regular (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H)
    (lam : Dual K H)
    (hreg : ∀ α ∈ posRootsFinset (IsKilling.rootSystem H) b,
      lam ((IsKilling.rootSystem H).coroot α) ≠ 0) :
    ∃ (f : Fin (Module.finrank K H) → linearInvariants H)
      (Φ : MvPowerSeries (Fin (Module.finrank K H)) K ≃ₐ[K]
        MvPowerSeries (Fin (Module.finrank K H)) K),
      Function.Bijective (MvPolynomial.aeval (R := K) f) ∧
      ∀ i, Φ (MvPowerSeries.X i) =
        embedAt B lam (f i : SymmetricAlgebra K H) -
          MvPowerSeries.C (SymmetricAlgebra.lift lam (f i : SymmetricAlgebra K H)) := by
  classical
  obtain ⟨f, _, _, hbij, _, _, c, hc0, hJac⟩ := exists_basicInvariants_and_jacobian b B
  let g : Fin (Module.finrank K H) → MvPowerSeries (Fin (Module.finrank K H)) K := fun i ↦
    embedAt B lam (f i : SymmetricAlgebra K H) -
      MvPowerSeries.C (SymmetricAlgebra.lift lam (f i : SymmetricAlgebra K H))
  have hg0 : ∀ i, MvPowerSeries.constantCoeff (g i) = 0 := fun i ↦ by
    simp [g, constantCoeff_embedAt]
  have hJdet : (Matrix.of fun i j ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (g i))).det
      = c * ∏ α ∈ posRootsFinset (IsKilling.rootSystem H) b,
        lam ((IsKilling.rootSystem H).coroot α) := by
    let Mg := Matrix.of fun i j ↦
      MvPowerSeries.pderiv j (embedAt B lam (f i : SymmetricAlgebra K H))
    have hmat : (Matrix.of fun i j ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (g i))) =
        MvPowerSeries.constantCoeff.mapMatrix Mg := by
      ext i j
      simp [g, Mg, MvPowerSeries.pderiv_C]
    have hmap := RingHom.map_det (MvPowerSeries.constantCoeff (σ := Fin (Module.finrank K H))
      (R := K)) Mg
    rw [hmat, ← hmap, det_pderiv_embedAt, constantCoeff_embedAt, hJac, map_mul,
      AlgHom.commutes, weylDiscriminant_def, map_prod]
    simp
  have hJunit : IsUnit
      (Matrix.of fun i j ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (g i))).det := by
    rw [hJdet]
    exact isUnit_iff_ne_zero.mpr
      (mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr hreg))
  let Φ := MvPowerSeries.formalInverseEquiv hg0 hJunit
  exact ⟨f, Φ, hbij, fun i ↦ MvPowerSeries.formalInverseEquiv_X hg0 hJunit i⟩

/-- **Formal IFT at the Weyl vector `ρ`** (hence for `Z(U(L))` via `hcProjection b` at `0`). -/
theorem exists_formalInverseEquiv_weylVector (b : (IsKilling.rootSystem H).Base)
    (B : Module.Basis (Fin (Module.finrank K H)) K H) :
    ∃ (f : Fin (Module.finrank K H) → linearInvariants H)
      (Φ : MvPowerSeries (Fin (Module.finrank K H)) K ≃ₐ[K]
        MvPowerSeries (Fin (Module.finrank K H)) K),
      Function.Bijective (MvPolynomial.aeval (R := K) f) ∧
      ∀ i, Φ (MvPowerSeries.X i) =
        embedAt B (weylVector (IsKilling.rootSystem H) b) (f i : SymmetricAlgebra K H) -
          MvPowerSeries.C
            (SymmetricAlgebra.lift (weylVector (IsKilling.rootSystem H) b)
              (f i : SymmetricAlgebra K H)) :=
  exists_formalInverseEquiv_regular b B (weylVector (IsKilling.rootSystem H) b)
    (fun α _ ↦ TauCeti.coroot'_weylVector_ne_zero (IsKilling.rootSystem H) b α)

end FormalIFTRegular

/-! ### 4. Formal Inverse Function Theorem at Singular Wall Weights -/

section FormalIFTWall

/-- Positive rank of a Cartan subalgebra admitting a root. -/
theorem finrank_pos_of_root (α₀ : H.root) : 0 < Module.finrank K H :=
  Module.finrank_pos_iff.mpr ⟨⟨(IsKilling.rootSystem H).coroot α₀, 0, coroot_ne_zero α₀⟩⟩

/-- **Wall-adapted basis** of `H` for a root `α₀`: index `0` is `coroot α₀` and indices `j ≠ 0`
lie in `ker (root α₀)` (hence are fixed by `coreflection α₀`). -/
noncomputable def wallAdaptedBasis (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (α₀ : H.root) : Module.Basis (Fin (Module.finrank K H)) K H := by
  let RS := IsKilling.rootSystem H
  let r := Module.finrank K H
  have hr : 0 < r := finrank_pos_of_root (H := H) α₀
  have hne : RS.root α₀ ≠ 0 := by
    intro h0
    have h2 : RS.root α₀ (RS.coroot α₀) = 2 := RS.root_coroot_two α₀
    rw [h0, LinearMap.zero_apply] at h2
    exact two_ne_zero h2.symm
  let Kα : Submodule K H := LinearMap.ker (RS.root α₀)
  have hsurj : Function.Surjective (RS.root α₀) := by
    obtain ⟨x, hx⟩ : ∃ x : H, RS.root α₀ x ≠ 0 := by
      by_contra h; push Not at h; exact hne (LinearMap.ext h)
    intro y; exact ⟨(y * (RS.root α₀ x)⁻¹) • x, by simp [map_smul, smul_eq_mul, hx]⟩
  have hKdim : Module.finrank K Kα = r - 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (RS.root α₀)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self] at h1
    have h1' : 1 + Module.finrank K Kα = r := h1
    omega
  let Bker : Module.Basis (Fin (r - 1)) K Kα := Module.finBasisOfFinrankEq K Kα hKdim
  have heq : (r - 1) + 1 = r := Nat.sub_add_cancel hr
  let vec' : Fin ((r - 1) + 1) → H := Fin.cases (RS.coroot α₀) (fun j ↦ (Bker j : H))
  have hli' : LinearIndependent K vec' := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    rw [Fin.sum_univ_succ] at hsum
    have h0_eval := congrArg (RS.root α₀) hsum
    have hrc : RS.root α₀ (RS.coroot α₀) = 2 := RS.root_coroot_two α₀
    simp only [vec', Fin.cases_zero, Fin.cases_succ, map_add, map_sum, map_smul, map_zero,
      smul_eq_mul, hrc] at h0_eval
    have hker_zero : ∑ j : Fin (r - 1), g j.succ * RS.root α₀ (Bker j : H) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [LinearMap.mem_ker.mp (Bker j).2, mul_zero]
    rw [hker_zero, add_zero] at h0_eval
    have hg0 : g 0 = 0 := (mul_eq_zero.mp h0_eval).resolve_right two_ne_zero
    have hsum_ker : ∑ j : Fin (r - 1), g j.succ • Bker j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]
      simpa [vec', hg0] using hsum
    have hgj : ∀ j : Fin (r - 1), g j.succ = 0 :=
      Fintype.linearIndependent_iff.mp Bker.linearIndependent (fun j ↦ g j.succ) hsum_ker
    intro i
    refine Fin.cases hg0 hgj i
  have hli : LinearIndependent K (vec' ∘ finCongr heq.symm) :=
    hli'.comp (finCongr heq.symm) (finCongr heq.symm).injective
  have _ : Nonempty (Fin (Module.finrank K H)) := ⟨⟨0, hr⟩⟩
  exact basisOfLinearIndependentOfCardEqFinrank hli (by simp)

theorem wallAdaptedBasis_zero (α₀ : H.root) :
    wallAdaptedBasis H α₀ ⟨0, finrank_pos_of_root (H := H) α₀⟩ =
      (IsKilling.rootSystem H).coroot α₀ := by
  simp only [wallAdaptedBasis, coe_basisOfLinearIndependentOfCardEqFinrank, Function.comp_apply]
  rfl

theorem wallAdaptedBasis_mem_ker (α₀ : H.root)
    {j : Fin (Module.finrank K H)} (hj : j ≠ ⟨0, finrank_pos_of_root (H := H) α₀⟩) :
    (IsKilling.rootSystem H).root α₀ (wallAdaptedBasis H α₀ j) = 0 := by
  have hj0 : j.1 ≠ 0 := fun h ↦ hj (Fin.ext h)
  simp only [wallAdaptedBasis, coe_basisOfLinearIndependentOfCardEqFinrank, Function.comp_apply]
  let idx : Fin ((Module.finrank K H - 1) + 1) :=
    finCongr (Nat.sub_add_cancel (finrank_pos_of_root (H := H) α₀)).symm j
  have hidx0 : idx ≠ 0 := fun h ↦ hj0 (by simpa [idx, finCongr] using congrArg Fin.val h)
  obtain ⟨k, hk⟩ := Fin.exists_succ_eq_of_ne_zero hidx0
  change (IsKilling.rootSystem H).root α₀
    (Fin.cases ((IsKilling.rootSystem H).coroot α₀) _ idx) = 0
  rw [← hk, Fin.cases_succ]
  exact LinearMap.mem_ker.mp
    (Module.finBasisOfFinrankEq K (LinearMap.ker ((IsKilling.rootSystem H).root α₀)) _ k).2

omit [CharZero K] [IsAlgClosed K] in
private lemma negCoordEquiv_C {n : ℕ} (i₀ : Fin n) (r : K) :
    MvPowerSeries.negCoordEquiv i₀ (MvPowerSeries.C r) = MvPowerSeries.C r := by
  have h := (MvPowerSeries.negCoordEquiv i₀).commutes r
  simpa only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] using h

/-- On the wall `ν (coroot α₀) = 0`, expanding around `ν` in the adapted basis `wallAdaptedBasis`
intertwines the simple reflection `s_{α₀}` with negating coordinate `0`. -/
theorem embedAt_weylAct_wall (α₀ : H.root) {ν : Dual K H}
    (hν0 : ν ((IsKilling.rootSystem H).coroot α₀) = 0)
    (p : SymmetricAlgebra K H) :
    let B := wallAdaptedBasis H α₀
    let i₀ : Fin (Module.finrank K H) := ⟨0, finrank_pos_of_root (H := H) α₀⟩
    embedAt B ν (weylAct H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α₀) p) =
      MvPowerSeries.negCoordEquiv i₀ (embedAt B ν p) := by
  let RS := IsKilling.rootSystem H
  let B := wallAdaptedBasis H α₀
  let i₀ : Fin (Module.finrank K H) := ⟨0, finrank_pos_of_root (H := H) α₀⟩
  let s := RootPairing.weylGroup.ofIdx RS α₀
  change ((embedAt B ν).comp (weylAct H s).toAlgHom) p =
    ((MvPowerSeries.negCoordEquiv i₀).toAlgHom.comp (embedAt B ν)) p
  suffices h : (embedAt B ν).comp (weylAct H s).toAlgHom =
      (MvPowerSeries.negCoordEquiv i₀).toAlgHom.comp (embedAt B ν) by
    exact AlgHom.congr_fun h p
  apply SymmetricAlgebra.algHom_ext
  apply B.ext
  intro j
  change embedAt B ν (weylAct H s (ι K H (B j))) =
    MvPowerSeries.negCoordEquiv i₀ (embedAt B ν (ι K H (B j)))
  have hact : weylCorootRep H s (B j) = RS.coreflection α₀ (B j) := by
    simp [s, RS]
  rw [weylAct_ι, hact, embedAt_ι, embedAt_ι, toMvPowerSeries_ι_basis, map_add, negCoordEquiv_C]
  by_cases hj : j = i₀
  · subst hj
    rw [wallAdaptedBasis_zero, RootPairing.coreflection_apply_self, map_neg, map_neg, map_neg,
      hν0, neg_zero, map_zero, add_zero, add_zero, ← wallAdaptedBasis_zero α₀,
      toMvPowerSeries_ι_basis, MvPowerSeries.negCoordEquiv_X_self]
  · have hker : RS.root' α₀ (B j) = 0 := wallAdaptedBasis_mem_ker α₀ hj
    have hfix : RS.coreflection α₀ (B j) = B j := by
      rw [RootPairing.coreflection_apply, hker, zero_smul, sub_zero]
    rw [hfix, toMvPowerSeries_ι_basis, MvPowerSeries.negCoordEquiv_X_of_ne hj]

/-- **Formal IFT at a singular wall weight `ν`** (`ν (coroot α₀) = 0`, `ν (coroot α) ≠ 0` for all
positive roots `α ≠ α₀`): in the wall-adapted basis `B = wallAdaptedBasis H α₀`, the basic
invariants generate a `K`-algebra isomorphism
`Rhat ≃ₐ[K] MvPowerSeries.evenCoordSubalgebra i₀` (`≃ K[[X₀², X₁, ..., X_{r-1}]]`). -/
theorem exists_formalInverseEquiv_wall (b : (IsKilling.rootSystem H).Base)
    {α₀ : H.root} (hα₀ : α₀ ∈ posRootsFinset (IsKilling.rootSystem H) b)
    (ν : Dual K H)
    (hν0 : ν ((IsKilling.rootSystem H).coroot α₀) = 0)
    (hν_ne : ∀ α ∈ posRootsFinset (IsKilling.rootSystem H) b, α ≠ α₀ →
      ν ((IsKilling.rootSystem H).coroot α) ≠ 0) :
    let B := wallAdaptedBasis H α₀
    let i₀ : Fin (Module.finrank K H) := ⟨0, finrank_pos_of_root (H := H) α₀⟩
    ∃ (f : Fin (Module.finrank K H) → linearInvariants H)
      (Φ : MvPowerSeries (Fin (Module.finrank K H)) K ≃ₐ[K]
        MvPowerSeries.evenCoordSubalgebra (K := K) i₀),
      Function.Bijective (MvPolynomial.aeval (R := K) f) ∧
      ∀ i, (Φ (MvPowerSeries.X i) : MvPowerSeries (Fin (Module.finrank K H)) K) =
        embedAt B ν (f i : SymmetricAlgebra K H) -
          MvPowerSeries.C (SymmetricAlgebra.lift ν (f i : SymmetricAlgebra K H)) := by
  classical
  let RS := IsKilling.rootSystem H
  let B := wallAdaptedBasis H α₀
  let i₀ : Fin (Module.finrank K H) := ⟨0, finrank_pos_of_root (H := H) α₀⟩
  let Rhat := MvPowerSeries (Fin (Module.finrank K H)) K
  obtain ⟨f, _, _, hbij, _, _, c, hc0, hJac⟩ := exists_basicInvariants_and_jacobian b B
  let F : Fin (Module.finrank K H) → Rhat := fun i ↦
    embedAt B ν (f i : SymmetricAlgebra K H) -
      MvPowerSeries.C (SymmetricAlgebra.lift ν (f i : SymmetricAlgebra K H))
  have hF_even (i : Fin (Module.finrank K H)) :
      F i ∈ MvPowerSeries.evenCoordSubalgebra (K := K) i₀ := by
    rw [MvPowerSeries.mem_evenCoordSubalgebra_iff]
    change MvPowerSeries.negCoordEquiv i₀
        (embedAt B ν (f i : SymmetricAlgebra K H) -
          MvPowerSeries.C (SymmetricAlgebra.lift ν (f i : SymmetricAlgebra K H))) = F i
    rw [map_sub, ← embedAt_weylAct_wall α₀ hν0,
      weylAct_of_mem_linearInvariants (f i).2, negCoordEquiv_C]
  let sqEquiv := MvPowerSeries.sqCoordAlgEquiv (K := K) (two_ne_zero : (2 : K) ≠ 0) i₀
  let G : Fin (Module.finrank K H) → Rhat := fun i ↦ sqEquiv.symm ⟨F i, hF_even i⟩
  have hFG (i : Fin (Module.finrank K H)) :
      MvPowerSeries.sqCoordAlgHom (K := K) i₀ (G i) = F i := by
    rw [← MvPowerSeries.coe_sqCoordAlgEquiv_apply (two_ne_zero : (2 : K) ≠ 0) i₀]
    exact congrArg Subtype.val (sqEquiv.apply_symm_apply ⟨F i, hF_even i⟩)
  have hG0 (i : Fin (Module.finrank K H)) : MvPowerSeries.constantCoeff (G i) = 0 := by
    have h0 : MvPowerSeries.constantCoeff (F i) = 0 := by simp [F, constantCoeff_embedAt]
    rw [← hFG i, MvPowerSeries.constantCoeff_sqCoordAlgHom] at h0
    exact h0
  have hdetF : (Matrix.of fun i j ↦ MvPowerSeries.pderiv j (F i)).det =
      MvPowerSeries.C c * MvPowerSeries.X i₀ *
        ∏ α ∈ (posRootsFinset RS b).erase α₀, embedAt B ν (ι K H (RS.coroot α)) := by
    have hmat : (Matrix.of fun i j ↦ MvPowerSeries.pderiv j (F i)) =
        Matrix.of fun i j ↦ MvPowerSeries.pderiv j (embedAt B ν (f i : SymmetricAlgebra K H)) :=
      Matrix.ext fun i j ↦ by simp [F, MvPowerSeries.pderiv_C]
    rw [hmat, det_pderiv_embedAt, hJac, map_mul, AlgHom.commutes, weylDiscriminant_def, map_prod,
      ← Finset.mul_prod_erase _ _ hα₀]
    have hX0 : embedAt B ν (ι K H (RS.coroot α₀)) = MvPowerSeries.X i₀ := by
      rw [embedAt_ι, hν0, map_zero, add_zero, ← wallAdaptedBasis_zero α₀,
        toMvPowerSeries_ι_basis]
    rw [hX0, MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc]
  have hchain := MvPowerSeries.det_pderiv_sqCoordAlgHom (K := K) i₀ G
  have hdet_eq : (2 : Rhat) * MvPowerSeries.X i₀ *
      MvPowerSeries.sqCoordAlgHom (K := K) i₀
        (Matrix.of fun i j ↦ MvPowerSeries.pderiv j (G i)).det =
      MvPowerSeries.C c * MvPowerSeries.X i₀ *
        ∏ α ∈ (posRootsFinset RS b).erase α₀, embedAt B ν (ι K H (RS.coroot α)) := by
    rw [← hchain, ← hdetF]
    congr 1; exact Matrix.ext fun i j ↦ by simp [hFG i]
  have hcancel : (2 : Rhat) * MvPowerSeries.sqCoordAlgHom (K := K) i₀
      (Matrix.of fun i j ↦ MvPowerSeries.pderiv j (G i)).det =
      MvPowerSeries.C c *
        ∏ α ∈ (posRootsFinset RS b).erase α₀, embedAt B ν (ι K H (RS.coroot α)) := by
    have hX0_ne : (MvPowerSeries.X i₀ : Rhat) ≠ 0 := (MvPowerSeries.prime_X i₀).ne_zero
    apply mul_left_cancel₀ hX0_ne
    calc MvPowerSeries.X i₀ * ((2 : Rhat) * MvPowerSeries.sqCoordAlgHom (K := K) i₀
            (Matrix.of fun i j ↦ MvPowerSeries.pderiv j (G i)).det)
        = (2 : Rhat) * MvPowerSeries.X i₀ * MvPowerSeries.sqCoordAlgHom (K := K) i₀
            (Matrix.of fun i j ↦ MvPowerSeries.pderiv j (G i)).det := by ring
      _ = MvPowerSeries.C c * MvPowerSeries.X i₀ *
            ∏ α ∈ (posRootsFinset RS b).erase α₀, embedAt B ν (ι K H (RS.coroot α)) := hdet_eq
      _ = MvPowerSeries.X i₀ * (MvPowerSeries.C c *
            ∏ α ∈ (posRootsFinset RS b).erase α₀, embedAt B ν (ι K H (RS.coroot α))) := by ring
  have hJdetG : (2 : K) *
      (Matrix.of fun i j ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (G i))).det =
      c * ∏ α ∈ (posRootsFinset RS b).erase α₀, ν (RS.coroot α) := by
    have hc0' := congrArg MvPowerSeries.constantCoeff hcancel
    simp only [map_mul, map_ofNat, map_prod, MvPowerSeries.constantCoeff_C,
      MvPowerSeries.constantCoeff_sqCoordAlgHom, constantCoeff_embedAt, lift_ι_apply] at hc0'
    let MG := Matrix.of fun i j ↦ MvPowerSeries.pderiv j (G i)
    have hmap := RingHom.map_det (MvPowerSeries.constantCoeff (σ := Fin (Module.finrank K H))
      (R := K)) MG
    change (2 : K) * MvPowerSeries.constantCoeff MG.det = _ at hc0'
    rw [hmap] at hc0'
    exact hc0'
  have hJunitG : IsUnit
      (Matrix.of fun i j ↦ MvPowerSeries.constantCoeff (MvPowerSeries.pderiv j (G i))).det := by
    refine isUnit_iff_ne_zero.mpr fun h0 ↦ ?_
    rw [h0, mul_zero] at hJdetG
    refine mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun α hα ↦ ?_) hJdetG.symm
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hα
    exact hν_ne α hmem hne
  let Ψ := MvPowerSeries.formalInverseEquiv hG0 hJunitG
  refine ⟨f, Ψ.trans sqEquiv, hbij, fun i ↦ ?_⟩
  rw [AlgEquiv.trans_apply, MvPowerSeries.coe_sqCoordAlgEquiv_apply,
    MvPowerSeries.formalInverseEquiv_X hG0 hJunitG i, hFG i]

end FormalIFTWall

end LieModule
