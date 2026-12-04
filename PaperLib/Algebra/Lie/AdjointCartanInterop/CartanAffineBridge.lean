module

public import TauCeti.Algebra.Lie.AdjointAction.Basic
public import TauCeti.Algebra.Lie.AdjointAction.CartanConjugacy
public import TauCeti.Algebra.Lie.AdjointAction.CentralizerFiltration
public import TauCeti.Algebra.Lie.AdjointAction.ExpAdSubgroup
public import PaperLib.Algebra.Lie.Abelianization
public import PaperLib.Algebra.Lie.AffineLieAlgebra
public import PaperLib.Algebra.Lie.LoopGrading
public import PaperLib.Algebra.Lie.CentralExtension.Extension
public import PaperLib.Algebra.Lie.CentralExtension.GarlandCover
public import Mathlib.Algebra.Lie.SemiDirect
public import TauCeti.Algebra.Lie.Weights.Rank

import PaperLib.Algebra.Lie.CentralExtension.UniversalCover
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Tactic.Abel
import TauCeti.Algebra.Lie.BaseChange.Perfect
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Loop.Cocycle
import TauCeti.Algebra.Lie.Perfect

/-!
# Cartan Conjugacy Transport, Affine Loop Extensions, and Affine Lie Abelianization

This module bridges three Lie-algebraic themes across `TauCeti` and `PaperLib`:

1. **Cartan conjugacy, root-weight transport, and rank invariance**:
   general transport of generalized weight spaces, root spaces, weights, and roots along a Lie
   algebra equivalence `e` mapping a nilpotent subalgebra `H` onto `H'`, specialized via
   `TauCeti`'s inner-automorphism Cartan conjugacy (`TauCeti.intLieAlgebra`) to prove root-weight
   transport (`cartanConjugacy_transfers_rootWeights`) and rank invariance
   (`cartanConjugacy_invariant_rank`).
2. **Untwisted affine loop central extensions**:
   wrapping `LoopAlgebra.modeDerivOp` as a `LieDerivation`, proving skew-invariance of the residue
   pairing and `twoCocycleOfBilinear` under `modeDerivLieDeriv`, forming the central extension
   `affineLoopCentral` (`𝔤 ⊗ R[t, t⁻¹] ⊕ R c`) and the degree-extended untwisted affine Lie
   algebra `affineLoopExtended` (`𝔤 ⊗ R[t, t⁻¹] ⊕ R c ⊕ R d`), establishing the Jacobi and
   universal-cover bridge via `GarlandCover` (`affineLoop_centralExtension_jacobi_bridge`),
   proving perfectness of `affineLoopCentral` and one-dimensionality of
   `Abelianization K (affineLoopExtended ...)` over characteristic-zero fields, and lifting
   inner automorphisms `TauCeti.expAd` trivially on abelianization.
3. **Derived subalgebra, abelianization, and adjoint triviality of `LieAlgebra.Affine`**:
   identifying `derivedSeries K (LieAlgebra.Affine K V) 1` with the kernel of the trace character
   `affineLieTraceHom`, constructing `Abelianization K (LieAlgebra.Affine K V) ≃ₗ⁅K⁆ K`
   (`affineLie_derivedSubalgebra_abelianization`), proving that `LieAlgebra.Affine.adjointEquiv`
   acts trivially on abelianization, and supplying concrete witnesses on `aff(ℚ²)` and
   `(𝔰𝔩₂(ℚ))̂`.

All results are proved under standard Lean axioms.
-/

public section

universe u v

namespace LieAlgebra.AdjointCartanInterop

open LieAlgebra LieModule Module

/-! ### 1. Cartan Conjugacy, Root-Weight Transfer, and Rank Invariance -/

section CartanConjugacyBridge

section NilpotentTransport

variable {R L L' : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']
  {H : LieSubalgebra R L} {H' : LieSubalgebra R L'}
  [LieRing.IsNilpotent H] [LieRing.IsNilpotent H']

omit [LieRing.IsNilpotent H] [LieRing.IsNilpotent H'] in
private lemma map_symm_eq_of_map_eq (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H') :
    H'.map e.symm.toLieHom = H := by
  ext x
  rw [LieSubalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← he, LieSubalgebra.mem_map] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    have hzx : z = e.symm y := by
      rw [← hzy]
      exact (e.symm_apply_apply z).symm
    change e.symm y ∈ H
    rwa [← hzx]
  · intro hx
    refine ⟨e x, ?_, e.symm_apply_apply x⟩
    rw [← he, LieSubalgebra.mem_map]
    exact ⟨x, hx, rfl⟩

omit [LieRing.IsNilpotent H] [LieRing.IsNilpotent H'] in
private lemma toEnd_sub_smul_pow_conj (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : H → R) (y : H) (k : ℕ) (z : L) :
    e (((toEnd R H L y - χ y • (1 : Module.End R L)) ^ k) z) =
      ((toEnd R H' L' (e.ofSubalgebras H H' he y) - χ y • (1 : Module.End R L')) ^ k) (e z) := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply,
      one_apply_eq_self, toEnd_apply_apply, LieSubalgebra.coe_bracket_of_module,
      LieEquiv.ofSubalgebras_apply, map_sub, map_smul, LieEquiv.map_lie] at ih ⊢
    rw [ih]

private lemma mem_genWeightSpace_transfer_iff (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : H → R) (z : L) :
    z ∈ genWeightSpace L χ ↔
      e z ∈ genWeightSpace L' (χ ∘ (e.ofSubalgebras H H' he).symm) := by
  simp only [mem_genWeightSpace]
  constructor
  · intro hz y'
    obtain ⟨k, hk⟩ := hz ((e.ofSubalgebras H H' he).symm y')
    refine ⟨k, ?_⟩
    have hpow := toEnd_sub_smul_pow_conj e he χ ((e.ofSubalgebras H H' he).symm y') k z
    simp only [LieEquiv.apply_symm_apply] at hpow
    change (((toEnd R H' L' y' -
      χ ((e.ofSubalgebras H H' he).symm y') • (1 : Module.End R L')) ^ k) (e z)) = 0
    rw [← hpow, hk, map_zero]
  · intro hez y
    obtain ⟨k, hk⟩ := hez (e.ofSubalgebras H H' he y)
    refine ⟨k, ?_⟩
    apply e.injective
    change e ((((toEnd R H L y - χ y • (1 : Module.End R L)) ^ k) z)) = e 0
    rw [map_zero, toEnd_sub_smul_pow_conj]
    simpa only [Function.comp_apply, LieEquiv.symm_apply_apply] using hk

/-- Transport of generalized weight spaces along a Lie algebra equivalence `e : L ≃ₗ⁅R⁆ L'`
mapping a nilpotent subalgebra `H` onto `H'`. -/
theorem lieEquiv_map_genWeightSpace_eq (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : H → R) :
    (genWeightSpace L χ).toSubmodule.map e.toLinearMap =
      (genWeightSpace L' (χ ∘ (e.ofSubalgebras H H' he).symm)).toSubmodule := by
  ext z'
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_genWeightSpace_transfer_iff e he χ z).mp hz
  · intro hz'
    refine ⟨e.symm z', (mem_genWeightSpace_transfer_iff e he χ (e.symm z')).mpr ?_,
      e.apply_symm_apply z'⟩
    simpa using hz'

/-- Transport of root spaces along a Lie algebra equivalence `e : L ≃ₗ⁅R⁆ L'` mapping `H` onto
`H'`. -/
theorem lieEquiv_map_rootSpace_eq (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : H → R) :
    (rootSpace H χ).toSubmodule.map e.toLinearMap =
      (rootSpace H' (χ ∘ (e.ofSubalgebras H H' he).symm)).toSubmodule :=
  lieEquiv_map_genWeightSpace_eq e he χ

/-- Canonical `R`-linear equivalence between root spaces induced by a Lie algebra equivalence
`e : L ≃ₗ⁅R⁆ L'` carrying `H` onto `H'`. -/
def lieEquivRootSpaceLinearEquiv (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : H → R) :
    rootSpace H χ ≃ₗ[R] rootSpace H' (χ ∘ (e.ofSubalgebras H H' he).symm) :=
  LinearEquiv.ofSubmodules e.toLinearEquiv (rootSpace H χ).toSubmodule
    (rootSpace H' (χ ∘ (e.ofSubalgebras H H' he).symm)).toSubmodule
    (lieEquiv_map_rootSpace_eq e he χ)

@[simp]
theorem coe_lieEquivRootSpaceLinearEquiv (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : H → R) (x : rootSpace H χ) :
    ((lieEquivRootSpaceLinearEquiv e he χ x : rootSpace H' _) : L') = e (x : L) := by
  rfl

@[simp]
theorem coe_lieEquivRootSpaceLinearEquiv_symm (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : H → R) (y : rootSpace H' (χ ∘ (e.ofSubalgebras H H' he).symm)) :
    (((lieEquivRootSpaceLinearEquiv e he χ).symm y : rootSpace H χ) : L) = e.symm (y : L') := by
  rfl

private lemma genWeightSpace_transfer_ne_bot (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : Weight R H L) :
    genWeightSpace L' ((χ : H → R) ∘ (e.ofSubalgebras H H' he).symm) ≠ ⊥ := by
  intro hbot
  apply χ.genWeightSpace_ne_bot
  rw [LieSubmodule.eq_bot_iff]
  intro z hz
  have hz' : e z ∈ (genWeightSpace L' ((χ : H → R) ∘ (e.ofSubalgebras H H' he).symm)).toSubmodule :=
    (mem_genWeightSpace_transfer_iff e he χ z).mp hz
  rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hz'
  exact e.injective (hz'.trans (map_zero e).symm)

/-- Bijection between the weight sets `Weight R H L` and `Weight R H' L'` induced by a Lie
algebra equivalence `e : L ≃ₗ⁅R⁆ L'` mapping `H` onto `H'`. -/
def weightTransfer (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H') :
    Weight R H L ≃ Weight R H' L' where
  toFun χ := ⟨(χ : H → R) ∘ (e.ofSubalgebras H H' he).symm,
    genWeightSpace_transfer_ne_bot e he χ⟩
  invFun χ' := ⟨(χ' : H' → R) ∘ (e.symm.ofSubalgebras H' H (map_symm_eq_of_map_eq e he)).symm,
    genWeightSpace_transfer_ne_bot e.symm (map_symm_eq_of_map_eq e he) χ'⟩
  left_inv χ := by
    ext h
    change χ ((e.ofSubalgebras H H' he).symm
      ((e.symm.ofSubalgebras H' H (map_symm_eq_of_map_eq e he)).symm h)) = χ h
    congr 1
    ext
    simp [LieEquiv.ofSubalgebras_symm_apply]
  right_inv χ' := by
    ext h'
    change χ' ((e.symm.ofSubalgebras H' H (map_symm_eq_of_map_eq e he)).symm
      ((e.ofSubalgebras H H' he).symm h')) = χ' h'
    congr 1
    ext
    simp [LieEquiv.ofSubalgebras_symm_apply]

@[simp]
theorem weightTransfer_coe (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H') (χ : Weight R H L) :
    (weightTransfer e he χ : H' → R) = (χ : H → R) ∘ (e.ofSubalgebras H H' he).symm := by
  rfl

theorem weightTransfer_apply (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H') (χ : Weight R H L)
    (h' : H') :
    weightTransfer e he χ h' = χ ((e.ofSubalgebras H H' he).symm h') := by
  rfl

theorem weightTransfer_isZero_iff (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : Weight R H L) :
    (weightTransfer e he χ).IsZero ↔ χ.IsZero := by
  simp only [Weight.IsZero, weightTransfer_coe]
  constructor
  · intro h
    ext y
    have hy := congrFun h (e.ofSubalgebras H H' he y)
    simpa using hy
  · intro h
    ext y'
    simp [h]

theorem finrank_rootSpace_weightTransfer (e : L ≃ₗ⁅R⁆ L') (he : H.map e.toLieHom = H')
    (χ : Weight R H L) :
    Module.finrank R (rootSpace H' (weightTransfer e he χ)) =
      Module.finrank R (rootSpace H χ) := by
  have hcoe : (weightTransfer e he χ : H' → R) = (χ : H → R) ∘ (e.ofSubalgebras H H' he).symm :=
    rfl
  rw [hcoe]
  exact (lieEquivRootSpaceLinearEquiv e he (χ : H → R)).symm.finrank_eq

end NilpotentTransport

section RootTransfer

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L]
  {H H' : LieSubalgebra K L} [H.IsCartanSubalgebra] [H'.IsCartanSubalgebra]
  [IsTriangularizable K H L] [IsTriangularizable K H' L]

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] [IsTriangularizable K H' L] in
/-- Bijection between the root sets `H.root` and `H'.root` induced by a Lie algebra automorphism
`e : L ≃ₗ⁅K⁆ L` carrying `H` onto `H'`. -/
def rootTransfer (e : L ≃ₗ⁅K⁆ L) (he : H.map e.toLieHom = H') : H.root ≃ H'.root where
  toFun α := ⟨weightTransfer e he α.1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (weightTransfer_isZero_iff e he α.1).not.mpr (H.isNonZero_coe_root α)⟩⟩
  invFun α' := ⟨(weightTransfer e he).symm α'.1, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, by
      have hne := H'.isNonZero_coe_root α'
      rw [← (weightTransfer e he).apply_symm_apply α'.1] at hne
      exact (not_congr (weightTransfer_isZero_iff e he _)).mp hne⟩⟩
  left_inv α := Subtype.ext ((weightTransfer e he).left_inv α.1)
  right_inv α' := Subtype.ext ((weightTransfer e he).right_inv α'.1)

omit [CharZero K] [IsKilling K L] [IsTriangularizable K H L] [IsTriangularizable K H' L] in
@[simp]
theorem rootTransfer_coe (e : L ≃ₗ⁅K⁆ L) (he : H.map e.toLieHom = H') (α : H.root) :
    ((rootTransfer e he α : H'.root) : Weight K H' L) = weightTransfer e he (α : Weight K H L) := by
  rfl

end RootTransfer

section CartanConjugacy

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [CharZero K] [IsAlgClosed K]
  [LieAlgebra ℚ L] [FiniteDimensional K L] [IsKilling K L]

/-- **Cartan conjugacy transfers weights and roots.** Over an algebraically closed field of
characteristic zero, any two Cartan subalgebras `H` and `H'` of a finite-dimensional Lie algebra
with nondegenerate Killing form are conjugate by an inner automorphism
`g ∈ TauCeti.intLieAlgebra K L`, inducing bijections on weights and roots together with linear
isomorphisms on all root spaces. -/
theorem cartanConjugacy_transfers_rootWeights (H H' : LieSubalgebra K L)
    [H.IsCartanSubalgebra] [H'.IsCartanSubalgebra] :
    ∃ (g : TauCeti.intLieAlgebra K L)
      (hg : H.map (TauCeti.intLieAlgebraLieEquiv g).toLieHom = H'),
      let τ : Weight K H L ≃ Weight K H' L :=
        weightTransfer (TauCeti.intLieAlgebraLieEquiv g) hg
      let ρ : H.root ≃ H'.root :=
        rootTransfer (TauCeti.intLieAlgebraLieEquiv g) hg
      (∀ α : H.root, (ρ α : Weight K H' L) = τ (α : Weight K H L)) ∧
        (∀ χ : Weight K H L,
          Nonempty (rootSpace H χ ≃ₗ[K] rootSpace H' (τ χ))) ∧
        (∀ χ : Weight K H L,
          Module.finrank K (rootSpace H' (τ χ)) = Module.finrank K (rootSpace H χ)) := by
  obtain ⟨g, hg⟩ := LieSubalgebra.exists_map_intLieAlgebraLieEquiv_eq H H'
  refine ⟨g, hg, ?_⟩
  dsimp only
  refine ⟨fun _ ↦ rfl, fun χ ↦ ?_, fun χ ↦ ?_⟩
  · exact ⟨lieEquivRootSpaceLinearEquiv (TauCeti.intLieAlgebraLieEquiv g) hg (χ : H → K)⟩
  · exact finrank_rootSpace_weightTransfer (TauCeti.intLieAlgebraLieEquiv g) hg χ

/-- Any two Cartan subalgebras of a finite-dimensional Killing Lie algebra over an algebraically
closed field of characteristic zero have the same dimension, directly by Cartan conjugacy. -/
theorem cartanConjugacy_finrank_eq (H H' : LieSubalgebra K L)
    [H.IsCartanSubalgebra] [H'.IsCartanSubalgebra] :
    Module.finrank K H = Module.finrank K H' := by
  obtain ⟨g, hg⟩ := LieSubalgebra.exists_map_intLieAlgebraLieEquiv_eq H H'
  exact ((TauCeti.intLieAlgebraLieEquiv g).ofSubalgebras H H' hg).toLinearEquiv.finrank_eq

/-- **Rank invariance via Cartan conjugacy.** Any two Cartan subalgebras `H` and `H'` of a
finite-dimensional Killing Lie algebra over an algebraically closed field of characteristic zero
have equal dimension, and this common dimension equals `LieAlgebra.rank K L`. -/
theorem cartanConjugacy_invariant_rank (H H' : LieSubalgebra K L)
    [H.IsCartanSubalgebra] [H'.IsCartanSubalgebra] :
    Module.finrank K H = Module.finrank K H' ∧ Module.finrank K H = LieAlgebra.rank K L :=
  ⟨cartanConjugacy_finrank_eq H H', (LieSubalgebra.rank_eq_finrank_cartan H).symm⟩

end CartanConjugacy

end CartanConjugacyBridge

/-! ### 2. Untwisted Affine Loop Central Extension `𝔤 ⊗ R[t, t⁻¹] ⊕ R c ⊕ R d` -/

section AffineLoopCentralExtension

section ModeDerivSkew

variable (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L]

/-- The mode derivation `t ∂_t` on `loopAlgebra R ℤ L` bundled as a `LieDerivation`. -/
noncomputable def modeDerivLieDeriv :
    LieDerivation R (loopAlgebra R ℤ L) (loopAlgebra R ℤ L) where
  toLinearMap := LoopAlgebra.modeDerivOp R L
  leibniz' u v := by
    change LoopAlgebra.modeDerivOp R L ⁅u, v⁆ =
      ⁅u, LoopAlgebra.modeDerivOp R L v⁆ - ⁅v, LoopAlgebra.modeDerivOp R L u⁆
    rw [LoopAlgebra.modeDerivOp_lie, ← lie_skew v (LoopAlgebra.modeDerivOp R L u),
      sub_eq_add_neg, add_comm, neg_neg]

@[simp]
theorem modeDerivLieDeriv_apply (u : loopAlgebra R ℤ L) :
    modeDerivLieDeriv R L u = LoopAlgebra.modeDerivOp R L u := by
  rfl

theorem modeDerivLieDeriv_loopSingle (m : ℤ) (x : L) :
    modeDerivLieDeriv R L (LoopAlgebra.loopSingle m x) = m • LoopAlgebra.loopSingle (R := R) m x :=
  LoopAlgebra.modeDerivOp_loopSingle R L m x

/-- Skew-invariance of the residue pairing under the mode derivation `t ∂_t`. -/
theorem residuePairing_modeDeriv_skew (Φ : LinearMap.BilinForm R L)
    (u v : loopAlgebra R ℤ L) :
    LoopAlgebra.residuePairing R ℤ L Φ (LoopAlgebra.modeDerivOp R L u) v +
      LoopAlgebra.residuePairing R ℤ L Φ u (LoopAlgebra.modeDerivOp R L v) = 0 := by
  obtain ⟨fu, rfl⟩ := (LoopAlgebra.toFinsupp R ℤ L).symm.surjective u
  obtain ⟨fv, rfl⟩ := (LoopAlgebra.toFinsupp R ℤ L).symm.surjective v
  refine Finsupp.induction_linear fu (by simp) (fun a₁ a₂ ih₁ ih₂ ↦ ?_) (fun m x ↦ ?_)
  · simp only [map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢
    linear_combination ih₁ + ih₂
  · refine Finsupp.induction_linear fv (by simp) (fun b₁ b₂ ih₁ ih₂ ↦ ?_) (fun n y ↦ ?_)
    · simp only [map_add] at ih₁ ih₂ ⊢
      linear_combination ih₁ + ih₂
    · rw [LoopAlgebra.toFinsupp_symm_single, LoopAlgebra.toFinsupp_symm_single,
        ← LoopAlgebra.loopSingle_def, ← LoopAlgebra.loopSingle_def,
        LoopAlgebra.modeDerivOp_loopSingle, LoopAlgebra.modeDerivOp_loopSingle,
        LoopAlgebra.loopSingle_def, LoopAlgebra.loopSingle_def, map_zsmul, LinearMap.smul_apply,
        map_zsmul, TauCeti.LieAlgebra.LoopAlgebra.residuePairing_single_tmul]
      split_ifs with h
      · have hm : m = -n := eq_neg_of_add_eq_zero_left h
        subst hm
        simp
      · simp

/-- Skew-invariance of `LoopAlgebra.twoCocycleOfBilinear` under `modeDerivLieDeriv`. -/
theorem twoCocycleOfBilinear_modeDeriv_skew [HasUniqueDiv R] (Φ : LinearMap.BilinForm R L)
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (u v : loopAlgebra R ℤ L) :
    (LoopAlgebra.twoCocycleOfBilinear R ℤ L Φ hΦ hΦs :
        LieModule.Cohomology.twoCochain R (loopAlgebra R ℤ L)
          (TrivialLieModule R (loopAlgebra R ℤ L) R))
        (modeDerivLieDeriv R L u) v +
      (LoopAlgebra.twoCocycleOfBilinear R ℤ L Φ hΦ hΦs :
        LieModule.Cohomology.twoCochain R (loopAlgebra R ℤ L)
          (TrivialLieModule R (loopAlgebra R ℤ L) R))
        u (modeDerivLieDeriv R L v) = 0 := by
  apply (TrivialLieModule.equiv R (loopAlgebra R ℤ L) R).injective
  simp only [map_add, map_zero, LoopAlgebra.twoCocycleOfBilinear_coe,
    LoopAlgebra.twoCochainOfBilinear_apply_apply, LinearEquiv.apply_symm_apply,
    modeDerivLieDeriv_apply]
  exact residuePairing_modeDeriv_skew R L Φ u v

end ModeDerivSkew

section CentralAndExtended

variable (R L : Type*) [CommRing R] [HasUniqueDiv R] [LieRing L] [LieAlgebra R L]
  (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

/-- The untwisted affine central extension `𝔤 ⊗ R[t, t⁻¹] ⊕ R c` built from
`LoopAlgebra.twoCocycleOfBilinear`. -/
noncomputable abbrev affineLoopCentral :=
  LieAlgebra.ofTwoCocycle (LoopAlgebra.twoCocycleOfBilinear R ℤ L Φ hΦ hΦs)

/-- The canonical central-extension projection `affineLoopCentral R L Φ hΦ hΦs →ₗ⁅R⁆
loopAlgebra R ℤ L`. -/
noncomputable abbrev affineLoopCentralProj :
    affineLoopCentral R L Φ hΦ hΦs →ₗ⁅R⁆ loopAlgebra R ℤ L :=
  LieAlgebra.ofTwoCocycle.proj (LoopAlgebra.twoCocycleOfBilinear R ℤ L Φ hΦ hΦs)

/-- `affineLoopCentralProj` is a central extension of `loopAlgebra R ℤ L`. -/
theorem affineLoopCentral_proj_isCentralExtension :
    (affineLoopCentralProj R L Φ hΦ hΦs).IsCentralExtension :=
  LieHom.isCentralExtension_ofTwoCocycle_proj (LoopAlgebra.twoCocycleOfBilinear R ℤ L Φ hΦ hΦs)

/-- The degree derivation `d = t ∂_t` lifted to `affineLoopCentral`, killing the central element
`c`. -/
noncomputable def affineLoopCentralModeDeriv :
    LieDerivation R (affineLoopCentral R L Φ hΦ hΦs) (affineLoopCentral R L Φ hΦ hΦs) :=
  LieAlgebra.ofTwoCocycle.derivation (LoopAlgebra.twoCocycleOfBilinear R ℤ L Φ hΦ hΦs)
    (modeDerivLieDeriv R L) (twoCocycleOfBilinear_modeDeriv_skew R L Φ hΦ hΦs)

@[simp]
theorem affineLoopCentralModeDeriv_ofProd (u : loopAlgebra R ℤ L)
    (z : TrivialLieModule R (loopAlgebra R ℤ L) R) :
    affineLoopCentralModeDeriv R L Φ hΦ hΦs (LieAlgebra.ofProd _ (u, z)) =
      LieAlgebra.ofProd _ (LoopAlgebra.modeDerivOp R L u, 0) :=
  LieAlgebra.ofTwoCocycle.derivation_ofProd _ (modeDerivLieDeriv R L)
    (twoCocycleOfBilinear_modeDeriv_skew R L Φ hΦ hΦs) u z

@[simp]
theorem affineLoopCentralModeDeriv_centralElement :
    affineLoopCentralModeDeriv R L Φ hΦ hΦs (LieAlgebra.ofTwoCocycle.centralElement _) = 0 := by
  rw [← (LieAlgebra.ofProd _).apply_symm_apply (LieAlgebra.ofTwoCocycle.centralElement _),
    LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement, affineLoopCentralModeDeriv_ofProd,
    map_zero, ← Prod.zero_eq_mk, LieAlgebra.of_zero]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The Lie algebra homomorphism `R →ₗ⁅R⁆ LieDerivation R (affineLoopCentral ...) ...`
sending `β ↦ β • affineLoopCentralModeDeriv`. -/
noncomputable def affineLoopDegreeHom :
    R →ₗ⁅R⁆ LieDerivation R (affineLoopCentral R L Φ hΦ hΦs) (affineLoopCentral R L Φ hΦ hΦs) where
  toFun r := r • affineLoopCentralModeDeriv R L Φ hΦ hΦs
  map_add' r₁ r₂ := add_smul r₁ r₂ _
  map_smul' r₁ r₂ := mul_smul r₁ r₂ _
  map_lie' {r₁ r₂} := by
    change (r₁ * r₂ - r₂ * r₁) • affineLoopCentralModeDeriv R L Φ hΦ hΦs =
      ⁅r₁ • affineLoopCentralModeDeriv R L Φ hΦ hΦs,
        r₂ • affineLoopCentralModeDeriv R L Φ hΦ hΦs⁆
    rw [mul_comm r₁ r₂, sub_self, zero_smul, lie_smul, smul_lie, lie_self, smul_zero, smul_zero]

@[simp]
theorem affineLoopDegreeHom_apply (r : R) :
    affineLoopDegreeHom R L Φ hΦ hΦs r = r • affineLoopCentralModeDeriv R L Φ hΦ hΦs := by
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The full untwisted affine Lie algebra `𝔤 ⊗ R[t, t⁻¹] ⊕ R c ⊕ R d`, constructed as the
semidirect product of `affineLoopCentral` by the degree derivation `affineLoopDegreeHom`. -/
noncomputable abbrev affineLoopExtended :=
  LieAlgebra.SemiDirectSum (affineLoopCentral R L Φ hΦ hΦs) R
    (affineLoopDegreeHom R L Φ hΦ hΦs)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Constructor `(u, α c, β d)` in `affineLoopExtended R L Φ hΦ hΦs`. -/
@[expose] noncomputable def affineLoopExtended.mk (u : loopAlgebra R ℤ L) (α β : R) :
    affineLoopExtended R L Φ hΦ hΦs :=
  ⟨LieAlgebra.ofProd _ (u, (TrivialLieModule.equiv R (loopAlgebra R ℤ L) R).symm α), β⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Canonical ideal inclusion `affineLoopCentral →ₗ⁅R⁆ affineLoopExtended`. -/
noncomputable abbrev affineLoopExtended.inl :
    affineLoopCentral R L Φ hΦ hΦs →ₗ⁅R⁆ affineLoopExtended R L Φ hΦ hΦs :=
  LieAlgebra.SemiDirectSum.inl (affineLoopDegreeHom R L Φ hΦ hΦs)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Canonical degree projection `affineLoopExtended →ₗ⁅R⁆ R`. -/
noncomputable abbrev affineLoopExtended.projr :
    affineLoopExtended R L Φ hΦ hΦs →ₗ⁅R⁆ R :=
  LieAlgebra.SemiDirectSum.projr (affineLoopDegreeHom R L Φ hΦ hΦs)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The short exact sequence `0 → affineLoopCentral → affineLoopExtended → R → 0`. -/
theorem affineLoopExtended_isExtension :
    LieAlgebra.IsExtension (affineLoopExtended.inl R L Φ hΦ hΦs)
      (affineLoopExtended.projr R L Φ hΦ hΦs) :=
  inferInstance

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp]
theorem affineLoopExtended.mk_left (u : loopAlgebra R ℤ L) (α β : R) :
    (affineLoopExtended.mk R L Φ hΦ hΦs u α β).left =
      LieAlgebra.ofProd _ (u, (TrivialLieModule.equiv R (loopAlgebra R ℤ L) R).symm α) :=
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp]
theorem affineLoopExtended.mk_right (u : loopAlgebra R ℤ L) (α β : R) :
    (affineLoopExtended.mk R L Φ hΦ hΦs u α β).right = β :=
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem affineLoopExtended.bracket_mk_loopSingle (x y : L) (m n : ℤ) (α₁ α₂ β₁ β₂ : R) :
    ⁅affineLoopExtended.mk R L Φ hΦ hΦs (LoopAlgebra.loopSingle m x) α₁ β₁,
      affineLoopExtended.mk R L Φ hΦ hΦs (LoopAlgebra.loopSingle n y) α₂ β₂⁆ =
      affineLoopExtended.mk R L Φ hΦ hΦs
        (LoopAlgebra.loopSingle (m + n) ⁅x, y⁆ +
          (β₁ * n) • LoopAlgebra.loopSingle n y -
          (β₂ * m) • LoopAlgebra.loopSingle m x)
        (if m + n = 0 then n • Φ x y else 0) 0 := by
  apply (LieAlgebra.SemiDirectSum.toProdl _).injective
  ext1
  · simp only [LieAlgebra.SemiDirectSum.toProdl_coe, LieAlgebra.SemiDirectSum.toProd_apply,
      LieAlgebra.SemiDirectSum.lie_eq_mk, affineLoopExtended.mk_left,
      affineLoopExtended.mk_right, affineLoopDegreeHom_apply, LieDerivation.coe_smul,
      Pi.smul_apply, affineLoopCentralModeDeriv_ofProd]
    apply (LieAlgebra.ofProdLinearEquiv _).symm.injective
    simp only [map_sub, map_add, map_smul, LieAlgebra.coe_ofProdLinearEquiv_symm,
      LieAlgebra.bracket_ofTwoCocycle, Equiv.symm_apply_apply, trivial_lie_zero, sub_zero,
      add_zero]
    rw [Prod.ext_iff]
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_mk, LoopAlgebra.lie_loopSingle,
        LoopAlgebra.modeDerivOp_loopSingle, ← Int.cast_smul_eq_zsmul R n,
        ← Int.cast_smul_eq_zsmul R m, smul_smul, mul_comm β₁ _, mul_comm β₂ _]
    · apply (TrivialLieModule.equiv R (loopAlgebra R ℤ L) R).injective
      simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_mk, smul_zero, sub_zero, add_zero,
        LinearEquiv.apply_symm_apply]
      rw [LoopAlgebra.twoCocycleOfBilinear_coe, LieModule.Cohomology.twoCochain_val_apply,
        LoopAlgebra.twoCochainOfBilinear_apply_apply, LinearEquiv.apply_symm_apply,
        LoopAlgebra.loopSingle_def, LoopAlgebra.loopSingle_def,
        TauCeti.LieAlgebra.LoopAlgebra.residuePairing_single_tmul]
  · simp [LieAlgebra.SemiDirectSum.toProdl_coe, LieAlgebra.SemiDirectSum.toProd_apply,
      LieAlgebra.SemiDirectSum.lie_eq_mk, trivial_lie_zero]

end CentralAndExtended

section JacobiAndUniversalCover

/-- A perfect Lie algebra `L` gives a perfect untwisted polynomial loop algebra
`loopAlgebra R ℤ L`. -/
theorem loopAlgebra_derivedSeries_one_eq_top {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (hL : LieAlgebra.derivedSeries R L 1 = ⊤) :
    LieAlgebra.derivedSeries R (loopAlgebra R ℤ L) 1 = ⊤ := by
  refine TauCeti.LieAlgebra.derivedSeries_one_eq_top_of_le_span_lie fun u _ ↦ ?_
  obtain ⟨f, rfl⟩ := (LoopAlgebra.toFinsupp R ℤ L).symm.surjective u
  refine Finsupp.induction_linear f (by rw [map_zero]; exact zero_mem _)
    (fun _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb) fun m x ↦ ?_
  rw [LoopAlgebra.toFinsupp_symm_single]
  have hmem := TauCeti.LieAlgebra.LoopAlgebra.single_add_tmul_mem_span_lie
    (R := R) (A := ℤ) (L := L) hL m 0 x
  rw [add_zero] at hmem
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨y, z, rfl⟩
  exact ⟨_, _, rfl⟩

/-- **Jacobi, central-extension, and universal-cover bridge for the untwisted affine loop
algebra.**
1. Every `2`-cocycle `c` on `loopAlgebra R ℤ L` satisfies the mode Jacobi identity and yields a
   central extension `ofTwoCocycle.proj c`.
2. In particular `twoCocycleOfBilinear R ℤ L Φ hΦ hΦs` satisfies the mode Jacobi identity and its
   central extension `affineLoopCentralProj R L Φ hΦ hΦs` is compatible with the lifted mode
   derivation `affineLoopCentralModeDeriv` (inducing `affineLoopExtended`).
3. Whenever `L` is perfect and `[Module.Projective R L]`, `loopAlgebra R ℤ L` is perfect and
   `GarlandCover.proj R (loopAlgebra R ℤ L)` is a universal central extension factoring uniquely
   through `affineLoopCentralProj R L Φ hΦ hΦs`. -/
theorem affineLoop_centralExtension_jacobi_bridge {R : Type u} {L : Type v} [CommRing R]
    [HasUniqueDiv R] [LieRing L] [LieAlgebra R L] (Φ : LinearMap.BilinForm R L)
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) :
    (∀ (c : LieModule.Cohomology.twoCocycle R (loopAlgebra R ℤ L)
        (TrivialLieModule R (loopAlgebra R ℤ L) R)),
      (∀ (k m n : ℤ) (x y z : L),
        c.1 (LoopAlgebra.loopSingle (k + m) ⁅x, y⁆) (LoopAlgebra.loopSingle n z) +
          c.1 (LoopAlgebra.loopSingle (m + n) ⁅y, z⁆) (LoopAlgebra.loopSingle k x) +
          c.1 (LoopAlgebra.loopSingle (n + k) ⁅z, x⁆) (LoopAlgebra.loopSingle m y) = 0) ∧
      (LieAlgebra.ofTwoCocycle.proj c).IsCentralExtension) ∧
    ((affineLoopCentralProj R L Φ hΦ hΦs).IsCentralExtension ∧
      (∀ v : affineLoopCentral R L Φ hΦ hΦs,
        affineLoopCentralProj R L Φ hΦ hΦs (affineLoopCentralModeDeriv R L Φ hΦ hΦs v) =
          modeDerivLieDeriv R L (affineLoopCentralProj R L Φ hΦ hΦs v))) ∧
    (LieAlgebra.derivedSeries R L 1 = ⊤ → Module.Projective R L →
      LieAlgebra.derivedSeries R (loopAlgebra R ℤ L) 1 = ⊤ ∧
      (LieAlgebra.GarlandCover.proj R (loopAlgebra R ℤ L)).IsUniversalCentralExtension.{max u v} ∧
      ∃! φ : LieAlgebra.GarlandCover R (loopAlgebra R ℤ L) →ₗ⁅R⁆ affineLoopCentral R L Φ hΦ hΦs,
        (affineLoopCentralProj R L Φ hΦ hΦs).comp φ =
          LieAlgebra.GarlandCover.proj R (loopAlgebra R ℤ L)) := by
  refine ⟨fun c ↦ ⟨fun k m n x y z ↦ ?_, LieHom.isCentralExtension_ofTwoCocycle_proj c⟩,
    ⟨affineLoopCentral_proj_isCentralExtension R L Φ hΦ hΦs, fun v ↦ by
      rw [affineLoopCentralModeDeriv, LieAlgebra.ofTwoCocycle.proj_derivation]⟩,
    fun hL hproj ↦ ?_⟩
  · have hc := (LieModule.Cohomology.mem_twoCocycle_iff_of_trivial _ _ _ c.1).mp c.2
      (LoopAlgebra.loopSingle k x) (LoopAlgebra.loopSingle m y) (LoopAlgebra.loopSingle n z)
    simp only [LoopAlgebra.lie_loopSingle] at hc
    have hzx : c.1 (LoopAlgebra.loopSingle (n + k) ⁅z, x⁆) (LoopAlgebra.loopSingle m y) =
        c.1 (LoopAlgebra.loopSingle m y) (LoopAlgebra.loopSingle (k + n) ⁅x, z⁆) := by
      rw [add_comm n k, ← lie_skew z x, map_neg, map_neg, LinearMap.neg_apply,
        LieModule.Cohomology.twoCochain_skew]
    rw [hzx, ← LieModule.Cohomology.twoCochain_skew c.1 (LoopAlgebra.loopSingle k x), hc]
    abel
  · have hloop : LieAlgebra.derivedSeries R (loopAlgebra R ℤ L) 1 = ⊤ :=
      loopAlgebra_derivedSeries_one_eq_top hL
    have : Module.Projective R (AddMonoidAlgebra R ℤ) :=
      Module.Projective.of_basis (AddMonoidAlgebra.basis ℤ R)
    have : Module.Projective R (loopAlgebra R ℤ L) := Module.Projective.tensorProduct
    have hu :
        (LieAlgebra.GarlandCover.proj R (loopAlgebra R ℤ L)).IsUniversalCentralExtension.{max u v}
          :=
      LieAlgebra.GarlandCover.isUniversalCentralExtension hloop
    exact ⟨hloop, hu, hu.existsUnique_lift (affineLoopCentral_proj_isCentralExtension R L Φ hΦ hΦs)⟩

end JacobiAndUniversalCover

section AffineAbelianization

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

/-- When `L` is perfect and `Φ ≠ 0` over a characteristic-zero field, the untwisted affine
central extension `affineLoopCentral K L Φ hΦ hΦs` is itself perfect. -/
theorem affineLoopCentral_derivedSeries_one_eq_top
    (hL : LieAlgebra.derivedSeries K L 1 = ⊤) (hΦ0 : Φ ≠ 0) :
    LieAlgebra.derivedSeries K (affineLoopCentral K L Φ hΦ hΦs) 1 = ⊤ := by
  let c := LoopAlgebra.twoCocycleOfBilinear K ℤ L Φ hΦ hΦs
  let E := affineLoopCentral K L Φ hΦ hΦs
  let p : E →ₗ⁅K⁆ loopAlgebra K ℤ L := affineLoopCentralProj K L Φ hΦ hΦs
  let K_c : E := LieAlgebra.ofTwoCocycle.centralElement c
  obtain ⟨x, y, hxy⟩ : ∃ x y : L, Φ x y ≠ 0 := by
    by_contra! h
    exact hΦ0 (LinearMap.ext₂ h)
  have hbracket :
      ⁅LieAlgebra.ofProd c (LoopAlgebra.loopSingle (R := K) 1 x, 0),
          LieAlgebra.ofProd c (LoopAlgebra.loopSingle (R := K) (-1) y, 0)⁆ +
        ⁅LieAlgebra.ofProd c (LoopAlgebra.loopSingle (R := K) 1 y, 0),
          LieAlgebra.ofProd c (LoopAlgebra.loopSingle (R := K) (-1) x, 0)⁆ =
        (-(2 * Φ x y)) • K_c := by
    apply (LieAlgebra.ofProdLinearEquiv c).symm.injective
    simp only [map_add, map_smul, LieAlgebra.coe_ofProdLinearEquiv_symm,
      LieAlgebra.bracket_ofTwoCocycle, Equiv.symm_apply_apply, trivial_lie_zero, sub_zero,
      add_zero]
    dsimp only [K_c, c]
    rw [LieAlgebra.ofTwoCocycle.ofProd_symm_centralElement]
    refine Prod.ext ?_ ?_
    · rw [Prod.fst_add, Prod.smul_mk, smul_zero, LoopAlgebra.lie_loopSingle,
        LoopAlgebra.lie_loopSingle, add_neg_cancel, ← lie_skew y x, map_neg, add_neg_cancel]
    · apply (TrivialLieModule.equiv K (loopAlgebra K ℤ L) K).injective
      rw [Prod.snd_add, Prod.smul_mk, map_add, map_smul, LinearEquiv.apply_symm_apply]
      simp_rw [LoopAlgebra.twoCocycleOfBilinear_coe, LieModule.Cohomology.twoCochain_val_apply,
        LoopAlgebra.twoCochainOfBilinear_apply_apply, LinearEquiv.apply_symm_apply,
        LoopAlgebra.loopSingle_def]
      rw [TauCeti.LieAlgebra.LoopAlgebra.residuePairing_single_tmul,
        TauCeti.LieAlgebra.LoopAlgebra.residuePairing_single_tmul]
      simp only [add_neg_cancel, ite_true, neg_zsmul, one_zsmul, hΦs.eq y x, smul_eq_mul]
      ring
  have hKc_mem : K_c ∈ LieAlgebra.derivedSeries K E 1 := by
    have hmem2 : (-(2 * Φ x y)) • K_c ∈ LieAlgebra.derivedSeries K E 1 := by
      rw [← hbracket]
      refine add_mem ?_ ?_ <;>
        exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
    have hne : -(2 * Φ x y) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hxy)
    have hsmul := (LieAlgebra.derivedSeries K E 1).smul_mem (-(2 * Φ x y))⁻¹ hmem2
    rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at hsmul
  have hker_le : p.ker ≤ LieAlgebra.derivedSeries K E 1 := by
    intro v hv
    obtain ⟨⟨u, z⟩, rfl⟩ := (LieAlgebra.ofProd c).surjective v
    rw [LieHom.mem_ker, LieAlgebra.ofTwoCocycle.proj_apply, Equiv.symm_apply_apply] at hv
    dsimp only at hv
    subst hv
    rw [LieAlgebra.ofTwoCocycle.ofProd_eq_add_smul_centralElement, ← Prod.zero_eq_mk,
      LieAlgebra.of_zero, zero_add]
    exact (LieAlgebra.derivedSeries K E 1).smul_mem _ hKc_mem
  have hmap : (LieAlgebra.derivedSeries K E 1).map p = ⊤ :=
    (affineLoopCentral_proj_isCentralExtension K L Φ hΦ hΦs).derivedSeries_map_eq_top
      (loopAlgebra_derivedSeries_one_eq_top hL)
  rw [eq_top_iff]
  intro v _
  have hpv : p v ∈ (LieAlgebra.derivedSeries K E 1).map p := hmap ▸ LieSubmodule.mem_top _
  obtain ⟨w, hpw⟩ := LieIdeal.mem_map_of_surjective (LieAlgebra.ofTwoCocycle.proj_surjective c) hpv
  have hdiff : v - w.1 ∈ p.ker := by
    rw [LieHom.mem_ker, map_sub, hpw, sub_self]
  have hvw := add_mem w.2 (hker_le hdiff)
  simpa only [add_sub_cancel] using hvw

private lemma lieIdeal_map_le_derivedSeries_of_derivedSeries_eq_top
    {R E G : Type*} [CommRing R] [LieRing E] [LieAlgebra R E] [LieRing G] [LieAlgebra R G]
    (f : E →ₗ⁅R⁆ G) (hE : LieAlgebra.derivedSeries R E 1 = ⊤) :
    (f.range : Submodule R G) ≤ (LieAlgebra.derivedSeries R G 1).toSubmodule := by
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ LieAlgebra.derivedSeries R E 1 := by
    rw [hE]
    exact LieSubmodule.mem_top _
  have hx' : x ∈ ((LieAlgebra.derivedSeries R E 1 : LieSubalgebra R E) : Submodule R E) := hx
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hx'
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx'
  rintro _ ⟨a, b, rfl⟩
  change f ⁅a, b⁆ ∈ LieAlgebra.derivedSeries R G 1
  rw [LieHom.map_lie]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top (f a)) (LieSubmodule.mem_top (f b))

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- When `L` is perfect and `Φ ≠ 0`, the first derived ideal of `affineLoopExtended K L Φ hΦ hΦs`
coincides with the range of `affineLoopExtended.inl` (equivalently, the kernel of `projr`). -/
theorem affineLoopExtended_derivedSeries_one_eq_range_inl
    (hL : LieAlgebra.derivedSeries K L 1 = ⊤) (hΦ0 : Φ ≠ 0) :
    (LieAlgebra.derivedSeries K (affineLoopExtended K L Φ hΦ hΦs) 1).toLieSubalgebra =
        (affineLoopExtended.inl K L Φ hΦ hΦs).range ∧
      LieAlgebra.derivedSeries K (affineLoopExtended K L Φ hΦ hΦs) 1 =
        (affineLoopExtended.projr K L Φ hΦ hΦs).ker := by
  let G := affineLoopExtended K L Φ hΦ hΦs
  let i := affineLoopExtended.inl K L Φ hΦ hΦs
  let p := affineLoopExtended.projr K L Φ hΦ hΦs
  have hle : LieAlgebra.derivedSeries K G 1 ≤ p.ker :=
    LieAlgebra.derivedSeries_one_le_ker p
  have hge : p.ker ≤ LieAlgebra.derivedSeries K G 1 := by
    have hex : i.range = p.ker := (affineLoopExtended_isExtension K L Φ hΦ hΦs).exact
    intro x hx
    have hx' : x ∈ (i.range : LieSubalgebra K G) := by
      rw [hex]
      exact hx
    exact lieIdeal_map_le_derivedSeries_of_derivedSeries_eq_top i
      (affineLoopCentral_derivedSeries_one_eq_top Φ hΦ hΦs hL hΦ0) hx'
  have hker : LieAlgebra.derivedSeries K G 1 = p.ker := le_antisymm hle hge
  refine ⟨?_, hker⟩
  exact (congrArg (fun I : LieIdeal K G ↦ (I : LieSubalgebra K G)) hker).trans
    (affineLoopExtended_isExtension K L Φ hΦ hΦs).exact.symm

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- When `L` is perfect and `Φ ≠ 0`, the abelianization of `affineLoopExtended K L Φ hΦ hΦs`
is canonically isomorphic to `K` via the degree projection `projr`. -/
noncomputable def affineLoopExtendedAbelianizationEquiv
    (hL : LieAlgebra.derivedSeries K L 1 = ⊤) (hΦ0 : Φ ≠ 0) :
    LieAlgebra.Abelianization K (affineLoopExtended K L Φ hΦ hΦs) ≃ₗ⁅K⁆ K :=
  { LieAlgebra.Abelianization.lift (affineLoopExtended.projr K L Φ hΦ hΦs) with
    invFun := fun β ↦ LieAlgebra.Abelianization.mk K _
      (LieAlgebra.SemiDirectSum.inr (affineLoopDegreeHom K L Φ hΦ hΦs) β)
    left_inv := fun q ↦ by
      obtain ⟨w, rfl⟩ := LieAlgebra.Abelianization.mk_surjective K _ q
      dsimp only
      rw [LieHom.toFun_eq_coe, LieAlgebra.Abelianization.lift_mk,
        LieAlgebra.Abelianization.mk_eq_mk_iff,
        (affineLoopExtended_derivedSeries_one_eq_range_inl Φ hΦ hΦs hL hΦ0).2,
        LieHom.mem_ker, map_sub, LieAlgebra.SemiDirectSum.projr_inr_apply, sub_self]
    right_inv := fun β ↦ by
      rw [LieHom.toFun_eq_coe, LieAlgebra.Abelianization.lift_mk,
        LieAlgebra.SemiDirectSum.projr_inr_apply] }

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp]
theorem affineLoopExtendedAbelianizationEquiv_mk
    (hL : LieAlgebra.derivedSeries K L 1 = ⊤) (hΦ0 : Φ ≠ 0)
    (w : affineLoopExtended K L Φ hΦ hΦs) :
    affineLoopExtendedAbelianizationEquiv Φ hΦ hΦs hL hΦ0 (LieAlgebra.Abelianization.mk K _ w) =
      w.right := by
  change LieAlgebra.Abelianization.lift (affineLoopExtended.projr K L Φ hΦ hΦs)
    (LieAlgebra.Abelianization.mk K _ w) = w.right
  rw [LieAlgebra.Abelianization.lift_mk]
  rfl

end AffineAbelianization

section InnerAutomorphismFunctoriality

section GeneralLift

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]

/-- Lift a Lie algebra automorphism `ψ : L ≃ₗ⁅R⁆ L` to the untwisted polynomial loop algebra
`loopAlgebra R ℤ L`. -/
noncomputable def loopAlgebraEquiv (ψ : L ≃ₗ⁅R⁆ L) :
    loopAlgebra R ℤ L ≃ₗ⁅R⁆ loopAlgebra R ℤ L :=
  { LieAlgebra.ExtendScalars.map (AlgHom.id R (AddMonoidAlgebra R ℤ)) ψ.toLieHom with
    invFun := LieAlgebra.ExtendScalars.map (AlgHom.id R (AddMonoidAlgebra R ℤ)) ψ.symm.toLieHom
    left_inv := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul p x => simp
      | add x y hx hy =>
        change (LieAlgebra.ExtendScalars.map (AlgHom.id R (AddMonoidAlgebra R ℤ)) ψ.symm.toLieHom)
          ((LieAlgebra.ExtendScalars.map (AlgHom.id R (AddMonoidAlgebra R ℤ)) ψ.toLieHom) (x + y)) =
          x + y
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy
    right_inv := fun u ↦ by
      induction u using TensorProduct.inductionOn with
      | tmul p x => simp
      | add x y hx hy =>
        change (LieAlgebra.ExtendScalars.map (AlgHom.id R (AddMonoidAlgebra R ℤ)) ψ.toLieHom)
          ((LieAlgebra.ExtendScalars.map (AlgHom.id R (AddMonoidAlgebra R ℤ)) ψ.symm.toLieHom)
            (x + y)) = x + y
        rw [map_add, map_add]
        exact congrArg₂ (· + ·) hx hy }

@[simp]
theorem loopAlgebraEquiv_loopSingle (ψ : L ≃ₗ⁅R⁆ L) (m : ℤ) (x : L) :
    loopAlgebraEquiv ψ (LoopAlgebra.loopSingle m x) =
      LoopAlgebra.loopSingle (R := R) m (ψ x) := by
  rfl

@[simp]
theorem loopAlgebraEquiv_symm (ψ : L ≃ₗ⁅R⁆ L) :
    (loopAlgebraEquiv ψ).symm = loopAlgebraEquiv ψ.symm := by
  rfl

theorem loopAlgebraEquiv_commute_modeDerivOp (ψ : L ≃ₗ⁅R⁆ L) (u : loopAlgebra R ℤ L) :
    loopAlgebraEquiv ψ (LoopAlgebra.modeDerivOp R L u) =
      LoopAlgebra.modeDerivOp R L (loopAlgebraEquiv ψ u) := by
  obtain ⟨f, rfl⟩ := (LoopAlgebra.toFinsupp R ℤ L).symm.surjective u
  refine Finsupp.induction_linear f (by simp) (fun a₁ a₂ h₁ h₂ ↦ by simp [h₁, h₂])
    fun m x ↦ ?_
  rw [LoopAlgebra.toFinsupp_symm_single, ← LoopAlgebra.loopSingle_def,
    LoopAlgebra.modeDerivOp_loopSingle, map_zsmul, loopAlgebraEquiv_loopSingle,
    LoopAlgebra.modeDerivOp_loopSingle]

theorem residuePairing_loopAlgebraEquiv (Φ : LinearMap.BilinForm R L) (ψ : L ≃ₗ⁅R⁆ L)
    (hψ : ∀ y z : L, Φ (ψ y) (ψ z) = Φ y z) (u v : loopAlgebra R ℤ L) :
    LoopAlgebra.residuePairing R ℤ L Φ (loopAlgebraEquiv ψ u) (loopAlgebraEquiv ψ v) =
      LoopAlgebra.residuePairing R ℤ L Φ u v := by
  obtain ⟨fu, rfl⟩ := (LoopAlgebra.toFinsupp R ℤ L).symm.surjective u
  obtain ⟨fv, rfl⟩ := (LoopAlgebra.toFinsupp R ℤ L).symm.surjective v
  refine Finsupp.induction_linear fu (by simp)
    (fun a₁ a₂ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
    fun m x ↦ Finsupp.induction_linear fv (by simp)
    (fun b₁ b₂ h₁ h₂ ↦ by simp only [map_add, h₁, h₂]) fun n y ↦ ?_
  rw [LoopAlgebra.toFinsupp_symm_single, LoopAlgebra.toFinsupp_symm_single,
    ← LoopAlgebra.loopSingle_def, ← LoopAlgebra.loopSingle_def, loopAlgebraEquiv_loopSingle,
    loopAlgebraEquiv_loopSingle]
  simp_rw [LoopAlgebra.loopSingle_def]
  rw [TauCeti.LieAlgebra.LoopAlgebra.residuePairing_single_tmul,
    TauCeti.LieAlgebra.LoopAlgebra.residuePairing_single_tmul, hψ x y]

end GeneralLift

section CentralAndExtendedLift

variable {R L : Type*} [CommRing R] [HasUniqueDiv R] [LieRing L] [LieAlgebra R L]
  (Φ : LinearMap.BilinForm R L) (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm)

/-- Lift an invariant automorphism `ψ : L ≃ₗ⁅R⁆ L` to `affineLoopCentral R L Φ hΦ hΦs`, acting
trivially on the central line. -/
noncomputable def affineLoopCentralEquiv (ψ : L ≃ₗ⁅R⁆ L)
    (hψ : ∀ y z : L, Φ (ψ y) (ψ z) = Φ y z) :
    affineLoopCentral R L Φ hΦ hΦs ≃ₗ⁅R⁆ affineLoopCentral R L Φ hΦ hΦs :=
  LieAlgebra.ofTwoCocycle.mapEquiv (LoopAlgebra.twoCocycleOfBilinear R ℤ L Φ hΦ hΦs)
    (loopAlgebraEquiv ψ) (LinearEquiv.refl R (TrivialLieModule R (loopAlgebra R ℤ L) R))
    (LoopAlgebra.twoCocycleOfBilinear R ℤ L Φ hΦ hΦs) fun u v ↦ by
      apply (TrivialLieModule.equiv R (loopAlgebra R ℤ L) R).injective
      simp [residuePairing_loopAlgebraEquiv Φ ψ hψ]

@[simp]
theorem affineLoopCentralEquiv_ofProd (ψ : L ≃ₗ⁅R⁆ L)
    (hψ : ∀ y z : L, Φ (ψ y) (ψ z) = Φ y z) (u : loopAlgebra R ℤ L)
    (z : TrivialLieModule R (loopAlgebra R ℤ L) R) :
    affineLoopCentralEquiv Φ hΦ hΦs ψ hψ (LieAlgebra.ofProd _ (u, z)) =
      LieAlgebra.ofProd _ (loopAlgebraEquiv ψ u, z) :=
  LieAlgebra.ofTwoCocycle.mapEquiv_ofProd _ (loopAlgebraEquiv ψ)
    (LinearEquiv.refl R (TrivialLieModule R (loopAlgebra R ℤ L) R)) _ _ u z

theorem affineLoopCentralEquiv_commute_modeDeriv (ψ : L ≃ₗ⁅R⁆ L)
    (hψ : ∀ y z : L, Φ (ψ y) (ψ z) = Φ y z) (v : affineLoopCentral R L Φ hΦ hΦs) :
    affineLoopCentralEquiv Φ hΦ hΦs ψ hψ (affineLoopCentralModeDeriv R L Φ hΦ hΦs v) =
      affineLoopCentralModeDeriv R L Φ hΦ hΦs (affineLoopCentralEquiv Φ hΦ hΦs ψ hψ v) := by
  obtain ⟨⟨u, z⟩, rfl⟩ := (LieAlgebra.ofProd _).surjective v
  simp [loopAlgebraEquiv_commute_modeDerivOp]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Extend a `Φ`-preserving automorphism `ψ : L ≃ₗ⁅R⁆ L` to `affineLoopExtended R L Φ hΦ hΦs`,
fixing both `c` and `d`. -/
noncomputable def affineLoopExtendedEquiv (ψ : L ≃ₗ⁅R⁆ L)
    (hψ : ∀ y z : L, Φ (ψ y) (ψ z) = Φ y z) :
    affineLoopExtended R L Φ hΦ hΦs ≃ₗ⁅R⁆ affineLoopExtended R L Φ hΦ hΦs where
  toFun w := ⟨affineLoopCentralEquiv Φ hΦ hΦs ψ hψ w.left, w.right⟩
  invFun w := ⟨(affineLoopCentralEquiv Φ hΦ hΦs ψ hψ).symm w.left, w.right⟩
  left_inv w := by
    cases w
    simp
  right_inv w := by
    cases w
    simp
  map_add' w₁ w₂ := by
    simp only [LieAlgebra.SemiDirectSum.add_eq_mk, map_add]
  map_smul' r w := by
    simp only [LieAlgebra.SemiDirectSum.smul_eq_mk, map_smul, RingHom.id_apply]
  map_lie' {w₁ w₂} := by
    apply (LieAlgebra.SemiDirectSum.toProdl _).injective
    simp only [LieAlgebra.SemiDirectSum.toProdl_coe, LieAlgebra.SemiDirectSum.toProd_apply,
      LieAlgebra.SemiDirectSum.lie_eq_mk, affineLoopDegreeHom_apply, LieDerivation.coe_smul,
      Pi.smul_apply, map_sub, map_add, LieEquiv.map_lie, map_smul,
      affineLoopCentralEquiv_commute_modeDeriv]

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp]
theorem affineLoopExtendedEquiv_right (ψ : L ≃ₗ⁅R⁆ L)
    (hψ : ∀ y z : L, Φ (ψ y) (ψ z) = Φ y z) (w : affineLoopExtended R L Φ hΦ hΦs) :
    (affineLoopExtendedEquiv Φ hΦ hΦs ψ hψ w).right = w.right := by
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem affineLoopExtendedEquiv_projr (ψ : L ≃ₗ⁅R⁆ L)
    (hψ : ∀ y z : L, Φ (ψ y) (ψ z) = Φ y z) (w : affineLoopExtended R L Φ hΦ hΦs) :
    affineLoopExtended.projr R L Φ hΦ hΦs (affineLoopExtendedEquiv Φ hΦ hΦs ψ hψ w) =
      affineLoopExtended.projr R L Φ hΦ hΦs w := by
  rfl

end CentralAndExtendedLift

section ExpAdLift

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [LieAlgebra ℚ L]

/-- Inner-automorphism `TauCeti.expAd` lift to `affineLoopCentral` whenever `Φ` is invariant
under `expAd x hx` (for instance `Φ = killingForm K L`). -/
noncomputable def expAdAffineLoopCentralEquiv (Φ : LinearMap.BilinForm K L) (hΦ : Φ.lieInvariant L)
    (hΦs : Φ.IsSymm) (x : L) (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0)
    (hinv : ∀ y z : L, Φ (TauCeti.expAd x hx y) (TauCeti.expAd x hx z) = Φ y z) :
    affineLoopCentral K L Φ hΦ hΦs ≃ₗ⁅K⁆ affineLoopCentral K L Φ hΦ hΦs :=
  affineLoopCentralEquiv Φ hΦ hΦs (TauCeti.expAd x hx) hinv

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Inner-automorphism `TauCeti.expAd` lift to `affineLoopExtended` whenever `Φ` is invariant
under `expAd x hx`. -/
noncomputable def expAdAffineLoopExtendedEquiv (Φ : LinearMap.BilinForm K L)
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (x : L)
    (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0)
    (hinv : ∀ y z : L, Φ (TauCeti.expAd x hx y) (TauCeti.expAd x hx z) = Φ y z) :
    affineLoopExtended K L Φ hΦ hΦs ≃ₗ⁅K⁆ affineLoopExtended K L Φ hΦ hΦs :=
  affineLoopExtendedEquiv Φ hΦ hΦs (TauCeti.expAd x hx) hinv

omit [LieAlgebra ℚ L] in
attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Any `Φ`-preserving automorphism `ψ : L ≃ₗ⁅K⁆ L` (in particular `TauCeti.expAd x hx` when
`Φ = killingForm K L`) acts trivially on the abelianization of
`affineLoopExtended K L Φ hΦ hΦs`. -/
theorem affineLoopExtendedEquiv_abelianizationCongr (Φ : LinearMap.BilinForm K L)
    (hΦ : Φ.lieInvariant L) (hΦs : Φ.IsSymm) (hL : LieAlgebra.derivedSeries K L 1 = ⊤)
    (hΦ0 : Φ ≠ 0) (ψ : L ≃ₗ⁅K⁆ L) (hψ : ∀ y z : L, Φ (ψ y) (ψ z) = Φ y z) :
    (affineLoopExtendedEquiv Φ hΦ hΦs ψ hψ).abelianizationCongr = LieEquiv.refl := by
  ext q
  obtain ⟨w, rfl⟩ := LieAlgebra.Abelianization.mk_surjective K _ q
  rw [LieEquiv.abelianizationCongr_mk, LieEquiv.refl_apply,
    LieAlgebra.Abelianization.mk_eq_mk_iff,
    (affineLoopExtended_derivedSeries_one_eq_range_inl Φ hΦ hΦs hL hΦ0).2,
    LieHom.mem_ker, map_sub, affineLoopExtendedEquiv_projr, sub_self]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- `TauCeti.expAd x hx` acts trivially on
`Abelianization K (affineLoopExtended K L (killingForm K L) ...)` for any perfect Lie algebra `L`
with nonzero Killing form. -/
theorem expAd_killingForm_abelianizationCongr (hL : LieAlgebra.derivedSeries K L 1 = ⊤)
    (hk0 : killingForm K L ≠ 0) (x : L) (hx : ∀ y, ∃ k, ((ad K L x) ^ k) y = 0) :
    let hinv : ∀ y z : L,
        killingForm K L (TauCeti.expAd x hx y) (TauCeti.expAd x hx z) = killingForm K L y z :=
      fun y z ↦ LieAlgebra.killingForm_of_equiv_apply (TauCeti.expAd x hx) y z
    (expAdAffineLoopExtendedEquiv (killingForm K L) (LieModule.traceForm_lieInvariant K L L)
        (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L L)) x hx
        hinv).abelianizationCongr =
      LieEquiv.refl :=
  affineLoopExtendedEquiv_abelianizationCongr (killingForm K L)
    (LieModule.traceForm_lieInvariant K L L)
    (LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm K L L))
    hL hk0 (TauCeti.expAd x hx) fun y z ↦
      LieAlgebra.killingForm_of_equiv_apply (TauCeti.expAd x hx) y z

end ExpAdLift

end InnerAutomorphismFunctoriality

end AffineLoopCentralExtension

/-! ### 3. Derived Subalgebra, Abelianization, and Adjoint Action on `LieAlgebra.Affine` -/

section AffineLieBridge

section TraceHom

variable (K V : Type*) [CommRing K] [AddCommGroup V] [Module K V]
  [Module.Free K V] [Module.Finite K V]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The trace Lie character `aff(V) →ₗ⁅K⁆ K` sending `(vec, lin)` to `LinearMap.trace K V lin`. -/
noncomputable def affineLieTraceHom : LieAlgebra.Affine K V →ₗ⁅K⁆ K where
  toFun w := LinearMap.trace K V w.lin
  map_add' w₁ w₂ := by simp
  map_smul' r w := by simp
  map_lie' {w₁ w₂} := by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self, LieAlgebra.Affine.lie_lin,
      map_sub, LinearMap.trace_comp_comm', sub_self]

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp]
theorem affineLieTraceHom_apply (w : LieAlgebra.Affine K V) :
    affineLieTraceHom K V w = LinearMap.trace K V w.lin := by
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem affineLieTraceHom_translationInl (x : V) :
    affineLieTraceHom K V (LieAlgebra.Affine.translationInl K V x) = 0 := by
  simp

attribute [local instance 100] LieRing.ofAssociativeRing in
theorem affineLieTraceHom_linearInr (u : Module.End K V) :
    affineLieTraceHom K V (LieAlgebra.Affine.linearInr K V u) = LinearMap.trace K V u := by
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- For any finite free nontrivial module `V`, `affineLieTraceHom K V` is surjective onto `K`. -/
theorem affineLieTraceHom_surjective [Nontrivial V] :
    Function.Surjective (affineLieTraceHom K V) := by
  let b := Module.Free.chooseBasis K V
  have hne : Nonempty (Module.Free.ChooseBasisIndex K V) := by
    by_contra h
    rw [not_nonempty_iff] at h
    let hEmpty := h
    have hsub : Subsingleton V := b.repr.toEquiv.subsingleton
    exact absurd hsub (not_subsingleton_iff_nontrivial.mpr inferInstance)
  obtain ⟨i₀⟩ := hne
  intro r
  refine ⟨LieAlgebra.Affine.linearInr K V
    (LieAlgebra.Affine.rankOneEnd (b.dualBasis i₀) (r • b i₀)), ?_⟩
  rw [affineLieTraceHom_linearInr, LieAlgebra.Affine.rankOneEnd_def, LinearMap.trace_smulRight,
    map_smul, Module.Basis.dualBasis_apply_self, smul_eq_mul]
  simp

end TraceHom

section DerivedAndAbelianization

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
  [Module.Free K V] [Module.Finite K V]

attribute [local instance 100] LieRing.ofAssociativeRing in
private lemma linearInr_mem_derivedSeries_of_trace_eq_zero {u : Module.End K V}
    (hu : LinearMap.trace K V u = 0) :
    LieAlgebra.Affine.linearInr K V u ∈ LieAlgebra.derivedSeries K (LieAlgebra.Affine K V) 1 := by
  classical
  let b := Module.Free.chooseBasis K V
  let e : Module.End K V ≃ₐ[K] Matrix (Module.Free.ChooseBasisIndex K V)
      (Module.Free.ChooseBasisIndex K V) K :=
    LinearMap.toMatrixAlgEquiv b
  let eLie : Module.End K V ≃ₗ⁅K⁆ Matrix (Module.Free.ChooseBasisIndex K V)
      (Module.Free.ChooseBasisIndex K V) K :=
    { e.toLinearEquiv with
      map_lie' := fun {a c} ↦ by
        change e (a * c - c * a) = e a * e c - e c * e a
        simp }
  have htr : (e u).trace = 0 := by
    change (LinearMap.toMatrix b b u).trace = 0
    rwa [← LinearMap.trace_eq_matrix_trace K b u]
  have hmem : e u ∈ LieAlgebra.derivedSeries K
      (Matrix (Module.Free.ChooseBasisIndex K V) (Module.Free.ChooseBasisIndex K V) K) 1 := by
    rw [TauCeti.derivedSeries_one_eq_slIdeal, TauCeti.mem_slIdeal_iff]
    exact htr
  let M := Matrix (Module.Free.ChooseBasisIndex K V) (Module.Free.ChooseBasisIndex K V) K
  have hmem' : e u ∈ Submodule.span K {⁅A, B⁆ | (A : M) (B : M)} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]
    exact hmem
  have hu_mem : u ∈ Submodule.span K {⁅a, c⁆ | (a : Module.End K V) (c : Module.End K V)} := by
    have hmap : Submodule.map eLie.symm.toLinearMap
        (Submodule.span K {⁅A, B⁆ | (A : M) (B : M)}) ≤
        Submodule.span K {⁅a, c⁆ | (a : Module.End K V) (c : Module.End K V)} := by
      rw [Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨A, B, rfl⟩, rfl⟩
      change eLie.symm ⁅A, B⁆ ∈ _
      rw [LieEquiv.map_lie]
      exact Submodule.subset_span ⟨eLie.symm A, eLie.symm B, rfl⟩
    exact hmap ⟨e u, hmem', e.symm_apply_apply u⟩
  refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hu_mem
  rintro _ ⟨a, c, rfl⟩
  rw [LieHom.map_lie]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The first derived ideal of `LieAlgebra.Affine K V` equals the kernel of
`affineLieTraceHom K V`. -/
theorem derivedSeries_affine_one_eq_ker_traceHom :
    LieAlgebra.derivedSeries K (LieAlgebra.Affine K V) 1 = (affineLieTraceHom K V).ker := by
  refine le_antisymm (LieAlgebra.derivedSeries_one_le_ker (affineLieTraceHom K V)) fun w hw ↦ ?_
  rw [LieHom.mem_ker, affineLieTraceHom_apply] at hw
  rw [LieAlgebra.Affine.eq_translationInl_add_linearInr K V w]
  refine add_mem ?_ (linearInr_mem_derivedSeries_of_trace_eq_zero hw)
  have hid : ⁅LieAlgebra.Affine.linearInr K V LinearMap.id,
      LieAlgebra.Affine.translationInl K V w.vec⁆ =
      LieAlgebra.Affine.translationInl K V w.vec := by
    simp
  rw [← hid]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Membership in `[aff(V), aff(V)]` is characterized by vanishing of the linear trace. -/
theorem mem_derivedSeries_affine_one_iff (w : LieAlgebra.Affine K V) :
    w ∈ LieAlgebra.derivedSeries K (LieAlgebra.Affine K V) 1 ↔ LinearMap.trace K V w.lin = 0 := by
  rw [derivedSeries_affine_one_eq_ker_traceHom, LieHom.mem_ker, affineLieTraceHom_apply]

variable (K V)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- For nontrivial finite free `V`, `Abelianization K (LieAlgebra.Affine K V)` is canonically
isomorphic as a `K`-Lie algebra to `K` via `Abelianization.lift (affineLieTraceHom K V)`. -/
noncomputable def affineLieAbelianizationEquiv [Nontrivial V] :
    LieAlgebra.Abelianization K (LieAlgebra.Affine K V) ≃ₗ⁅K⁆ K :=
  let s : K → LieAlgebra.Affine K V := fun r ↦
    let b := Module.Free.chooseBasis K V
    let i₀ : Module.Free.ChooseBasisIndex K V := by
      classical
      by_cases h : Nonempty (Module.Free.ChooseBasisIndex K V)
      · exact Classical.choice h
      · exfalso
        have : IsEmpty (Module.Free.ChooseBasisIndex K V) := not_nonempty_iff.mp h
        have hsub : Subsingleton V := b.repr.toEquiv.subsingleton
        exact absurd hsub (not_subsingleton_iff_nontrivial.mpr inferInstance)
    LieAlgebra.Affine.linearInr K V
      (LieAlgebra.Affine.rankOneEnd (b.dualBasis i₀) (r • b i₀))
  have hs : ∀ r : K, affineLieTraceHom K V (s r) = r := fun r ↦ by
    dsimp only [s]
    rw [affineLieTraceHom_linearInr, LieAlgebra.Affine.rankOneEnd_def, LinearMap.trace_smulRight,
      map_smul, Module.Basis.dualBasis_apply_self, smul_eq_mul]
    simp
  { LieAlgebra.Abelianization.lift (affineLieTraceHom K V) with
    invFun := fun r ↦ LieAlgebra.Abelianization.mk K (LieAlgebra.Affine K V) (s r)
    left_inv := fun q ↦ by
      obtain ⟨w, rfl⟩ := LieAlgebra.Abelianization.mk_surjective K _ q
      dsimp only
      rw [LieHom.toFun_eq_coe, LieAlgebra.Abelianization.lift_mk,
        LieAlgebra.Abelianization.mk_eq_mk_iff, derivedSeries_affine_one_eq_ker_traceHom,
        LieHom.mem_ker, map_sub, hs, sub_self]
    right_inv := fun r ↦ by
      rw [LieHom.toFun_eq_coe, LieAlgebra.Abelianization.lift_mk, hs] }

attribute [local instance 100] LieRing.ofAssociativeRing in
@[simp]
theorem affineLieAbelianizationEquiv_mk [Nontrivial V] (w : LieAlgebra.Affine K V) :
    affineLieAbelianizationEquiv K V (LieAlgebra.Abelianization.mk K _ w) =
      LinearMap.trace K V w.lin := by
  change LieAlgebra.Abelianization.lift (affineLieTraceHom K V)
    (LieAlgebra.Abelianization.mk K _ w) = _
  rw [LieAlgebra.Abelianization.lift_mk, affineLieTraceHom_apply]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Derived subalgebra and abelianization of `LieAlgebra.Affine K V`.** Over a commutative ring
`K` and a finite free `K`-module `V`,
1. `derivedSeries K (Affine K V) 1 = (affineLieTraceHom K V).ker` (equivalently, `w` lies in
   the derived subalgebra iff `LinearMap.trace K V w.lin = 0`), and
2. whenever `Nontrivial V`, `Abelianization K (Affine K V)` is isomorphic as a `K`-Lie algebra
   to `K`. -/
theorem affineLie_derivedSubalgebra_abelianization :
    LieAlgebra.derivedSeries K (LieAlgebra.Affine K V) 1 = (affineLieTraceHom K V).ker ∧
      (∀ w : LieAlgebra.Affine K V,
        w ∈ LieAlgebra.derivedSeries K (LieAlgebra.Affine K V) 1 ↔
          LinearMap.trace K V w.lin = 0) ∧
      (Nontrivial V → Nonempty (LieAlgebra.Abelianization K (LieAlgebra.Affine K V) ≃ₗ⁅K⁆ K)) :=
  ⟨derivedSeries_affine_one_eq_ker_traceHom,
    mem_derivedSeries_affine_one_iff,
    fun _ ↦ ⟨affineLieAbelianizationEquiv K V⟩⟩

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Any affine automorphism `a : V ≃ᵃ[K] V` acts trivially on `Abelianization K (Affine K V)` via
its adjoint action `LieAlgebra.Affine.adjointEquiv a`, because trace is conjugation-invariant. -/
theorem affineLie_adjointEquiv_acts_trivially_on_abelianization (a : V ≃ᵃ[K] V) :
    (LieAlgebra.Affine.adjointEquiv a).abelianizationCongr = LieEquiv.refl := by
  ext q
  obtain ⟨w, rfl⟩ := LieAlgebra.Abelianization.mk_surjective K _ q
  rw [LieEquiv.abelianizationCongr_mk, LieEquiv.refl_apply,
    LieAlgebra.Abelianization.mk_eq_mk_iff, mem_derivedSeries_affine_one_iff,
    LieAlgebra.Affine.sub_lin, map_sub, LieAlgebra.Affine.adjointEquiv_lin,
    LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearEquiv.comp_coe,
    LinearEquiv.self_trans_symm, LinearEquiv.refl_toLinearMap, LinearMap.comp_id, sub_self]

end DerivedAndAbelianization

end AffineLieBridge

/-! ### 4. Concrete Non-Degenerate Witnesses -/

section Witnesses

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Positive witness: `Abelianization ℚ (LieAlgebra.Affine ℚ (Fin 2 → ℚ))` is nontrivial,
isomorphic to `ℚ`, and separates a trace-one element from the trace-zero derived subalgebra. -/
theorem witness_affine_rat_fin_two_derived_and_abelianization :
    Nontrivial (LieAlgebra.Abelianization ℚ (LieAlgebra.Affine ℚ (Fin 2 → ℚ))) ∧
      Nonempty (LieAlgebra.Abelianization ℚ (LieAlgebra.Affine ℚ (Fin 2 → ℚ)) ≃ₗ⁅ℚ⁆ ℚ) ∧
      (⟨![1, 0], LinearMap.id⟩ : LieAlgebra.Affine ℚ (Fin 2 → ℚ)) ∉
        LieAlgebra.derivedSeries ℚ (LieAlgebra.Affine ℚ (Fin 2 → ℚ)) 1 ∧
      (⟨![1, 0], 0⟩ : LieAlgebra.Affine ℚ (Fin 2 → ℚ)) ∈
        LieAlgebra.derivedSeries ℚ (LieAlgebra.Affine ℚ (Fin 2 → ℚ)) 1 := by
  refine ⟨(affineLieAbelianizationEquiv ℚ (Fin 2 → ℚ)).symm.injective.nontrivial,
    ⟨affineLieAbelianizationEquiv ℚ (Fin 2 → ℚ)⟩, ?_, ?_⟩
  · rw [mem_derivedSeries_affine_one_iff]
    simp
  · rw [mem_derivedSeries_affine_one_iff]
    simp

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- Positive witness: the untwisted affine loop algebra of `𝔰𝔩₂(ℚ)` equipped with its Killing form
has perfect derived central extension and one-dimensional abelianization `≃ₗ⁅ℚ⁆ ℚ`. -/
theorem witness_affineLoop_sl_fin_two_rat :
    let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ
    let Φ := killingForm ℚ L
    let hΦ := LieModule.traceForm_lieInvariant ℚ L L
    let hΦs := LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm ℚ L L)
    LieAlgebra.derivedSeries ℚ (affineLoopCentral ℚ L Φ hΦ hΦs) 1 = ⊤ ∧
      Nontrivial (LieAlgebra.Abelianization ℚ (affineLoopExtended ℚ L Φ hΦ hΦs)) ∧
      Nonempty (LieAlgebra.Abelianization ℚ (affineLoopExtended ℚ L Φ hΦ hΦs) ≃ₗ⁅ℚ⁆ ℚ) := by
  let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℚ
  let Φ := killingForm ℚ L
  let hΦ := LieModule.traceForm_lieInvariant ℚ L L
  let hΦs := LinearMap.BilinForm.isSymm_iff.mpr (LieModule.traceForm_isSymm ℚ L L)
  have hL : LieAlgebra.derivedSeries ℚ L 1 = ⊤ :=
    LieAlgebra.SpecialLinear.derivedSeries_sl_fin_two_eq_top (isUnit_iff_ne_zero.mpr two_ne_zero)
  have hΦ0 : Φ ≠ 0 := (LieAlgebra.IsKilling.killingForm_nondegenerate ℚ L).ne_zero
  let e := affineLoopExtendedAbelianizationEquiv Φ hΦ hΦs hL hΦ0
  exact ⟨affineLoopCentral_derivedSeries_one_eq_top Φ hΦ hΦs hL hΦ0,
    e.symm.injective.nontrivial, ⟨e⟩⟩

end Witnesses

end LieAlgebra.AdjointCartanInterop
