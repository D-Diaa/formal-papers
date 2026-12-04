module

public import PaperLib.AlgebraicGeometry.Motives.MilnorKTheory
public import Mathlib.Data.Finsupp.SMulWithZero
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Milnor $K_2$ Steinberg Symbols, $(c, d)$-Siegel Cancellation, and $U_p$-Ordinary Norm Towers

Under standard Lean axioms, this module develops Kato's Beilinson--Siegel symbol calculus and
$p$-power norm stabilization (K. Kato, *Astérisque* **295**, 2004, §§2.2–2.9, Prop. 2.4, Thm. 2.6,
J. Milnor, *Introduction to Algebraic K-Theory*, 1971, §§9–11, A. Beilinson, *J. Soviet Math.*
**30**, 1985, §5), paired 1-to-1
(`\label{subsec:ks-steinberg-norm-tower}`):

## Main declarations & source correspondence

- `\label{def:ks-snt-milnor-bilin-cusp-unit}`, `\label{prop:ks-snt-milnor-k2-calculus}` &
  `\label{thm:ks-snt-dvr-cusp-tame-residue}`: `milnorSymbolTwoBilin`, `milnorSymbolTwoBilin_def`,
  `milnorSymbolTwoBilin_apply`, `IsCuspOneUnit`, `isCuspOneUnit_def`,
  `isCuspOneUnit_iff_residue_eq_one`, `milnorSymbolTwo_bimul`, `milnorSymbolTwo_one_left`,
  `milnorSymbolTwo_one_right`, `milnorSymbolTwo_inv_left`, `milnorSymbolTwo_inv_right`,
  `milnorSymbolTwo_pow_left`, `milnorSymbolTwo_pow_right`, `milnorSymbolTwo_zpow_left`,
  `milnorSymbolTwo_zpow_right`, `milnorSymbolTwo_swap_eq_neg`, `milnorSymbolTwo_skew_symm`,
  `milnorSymbolTwo_anti_diag`, `two_nsmul_milnorSymbolTwo_self`, `two_zsmul_milnorSymbolTwo_self`,
  `IsCuspOneUnit.one`, `IsCuspOneUnit.mul`, `IsCuspOneUnit.inv`, `IsCuspOneUnit.zpow`,
  `milnorKTameHom_units_map`, `milnorKTameHom_cuspOneUnit_left`,
  `milnorKTameHom_cuspOneUnit_right`, `milnorKTameHom_zpow_irreducible_mul_units`,
  `milnorKTameHom_zpow_irreducible_mul_cuspOneUnits`,
  `milnorKTameHom_zpow_irreducible_mul_cuspOneUnits_of_even`.
- `\label{def:ks-snt-diamond-smoothing}`, `\label{lem:ks-snt-smoothing-intertwining}` &
  `\label{thm:ks-snt-beilinson-siegel-cancellation}`: `groupElemLin`,
  `IsDiamondEquivariantSymbol`, `isDiamondEquivariantSymbol_def`, `siegelSmoothingOp`,
  `siegelSmoothingOp_def`, `siegelSmoothingOp_apply`, `leftDiamondSmoothingOp`,
  `leftDiamondSmoothingOp_def`, `leftDiamondSmoothingOp_apply`, `rightDiamondSmoothingOp`,
  `rightDiamondSmoothingOp_def`, `rightDiamondSmoothingOp_apply`, `smoothedSiegelPair`,
  `smoothedSiegelPair_def`, `siegelSmoothingOp_comm`,
  `leftDiamondSmoothingOp_rightDiamondSmoothingOp_comm`, `IsDiamondEquivariantSymbol.smul_left_one`,
  `IsDiamondEquivariantSymbol.smul_one_right`,
  `IsDiamondEquivariantSymbol.leftDiamondSmoothingOp_bilin`,
  `IsDiamondEquivariantSymbol.rightDiamondSmoothingOp_bilin`,
  `IsDiamondEquivariantSymbol.smoothedSiegelPair_eq_diamond_ops`,
  `smoothedSiegelPair_comm_cancellation`, `smoothedSiegelPair_comp_cancellation`,
  `smoothedSiegelPair_inv_eq_of_linearEquiv`.
- `\label{def:ks-snt-norm-tower-operators}` & `\label{thm:ks-snt-up-norm-stabilization}`:
  `iteratedNormAdd`, `iteratedNormAdd_zero`, `iteratedNormAdd_succ`, `normCompatibleSubmodule`,
  `mem_normCompatibleSubmodule_iff`, `normLimitProj`, `normLimitProj_apply`,
  `unramifiedEulerOperator`, `unramifiedEulerOperator_def`, `unramifiedEulerOperator_apply`,
  `IsUpTowerSequence`, `isUpTowerSequence_def`, `IsKatoZetaTowerSequence`,
  `isKatoZetaTowerSequence_def`, `ordinaryStabilizedSeq`, `ordinaryStabilizedSeq_apply`,
  `ordinaryStabilizedSeq_zero`, `katoStabilizedSeq`, `katoStabilizedSeq_zero`,
  `katoStabilizedSeq_succ`, `normStep_comp_normLimitProj`,
  `iteratedNormAdd_eq_of_mem_normCompatibleSubmodule`, `iteratedNormAdd_comp_up`,
  `IsUpTowerSequence.iteratedNormAdd_eq_up_pow`, `unramifiedEulerOperator_eigen_factorization`,
  `ordinaryStabilizedSeq_mem_normCompatibleSubmodule`,
  `katoStabilizedSeq_mem_normCompatibleSubmodule`, `katoStabilizedSeq_zero_eigen_factorization`.
- `\label{prop:ks-snt-rat-milnor-producers}`, `\label{def:ks-snt-siegel-tensor-module}`,
  `\label{thm:ks-snt-rank24-producer}` & `\label{thm:ks-snt-sharpness-counterexamples}`:
  `intAtPrimeUnit`, `coe_intAtPrimeUnit`, `isCuspOneUnit_intAtPrimeUnit_iff`, `sixAtFiveUnit`,
  `isCuspOneUnit_sixAtFiveUnit`, `sixAtFiveUnit_ne_one`, `eightAtSevenUnit`,
  `isCuspOneUnit_eightAtSevenUnit`, `eightAtSevenUnit_ne_one`, `fiveRatUnit`, `twoRatUnit`,
  `sevenRatUnit`, `threeRatUnit`, `ratPrimeTameHom_prime_intUnit_eq_zero_iff`,
  `ratPrimeTameHom_intUnit_pair_eq_zero`, `ratPrimeTameHom_five_two_ne_zero`,
  `milnorSymbolTwo_five_two_ne_zero`, `two_zsmul_milnorSymbolTwo_five_two_ne_zero`,
  `ratPrimeTameHom_seven_three_ne_zero`, `milnorSymbolTwo_seven_three_ne_zero`,
  `ratPrimeTameHom_seven_on_five_two_eq_zero`, `ratPrimeTameHom_five_on_seven_three_eq_zero`,
  `milnorSymbolTwo_five_two_ne_seven_three`, `SiegelUnitModule`, `SiegelUnitModule.ext`,
  `siegelUnitSingle`, `siegelUnitLinearEquiv`, `TensorSymbolModule`, `TensorSymbolModule.ext`,
  `tensorSymbolBilin`, `tensorSymbolBilin_apply`, `tensorSymbolLinearEquiv`,
  `ModFiveSevenSymbolModule`, `ModThreeFiveSymbolModule`, `modFiveSevenBasis`,
  `modFiveSevenBasisEquiv`, `card_modFiveSeven_index_eq_twenty_four`, `modFiveSevenSmoothedBase`,
  `modFiveSevenSmoothedBase_ne_zero`, `modFiveSeven_beilinson_siegel_cancellation`,
  `modFiveSevenNormStep`, `modFiveSevenUpOp`, `modFiveSevenTowerSeq`, `modFiveSevenKatoTowerSeq`,
  `modThreeFiveTowerSeq`, `modThreeFiveKatoTowerSeq`,
  `isDiamondEquivariantSymbol_tensorSymbolBilin`, `isDiamondEquivariantSymbol_modFiveSeven`,
  `isDiamondEquivariantSymbol_modThreeFive`, `isUpTowerSequence_modFiveSevenTowerSeq`,
  `isUpTowerSequence_modThreeFiveTowerSeq`, `isKatoZetaTowerSequence_modFiveSevenKatoTowerSeq`,
  `isKatoZetaTowerSequence_modThreeFiveKatoTowerSeq`,
  `modFiveSeven_stabilized_mem_normCompatibleSubmodule`, `modFiveSeven_stabilized_zero_ne_zero`,
  `modFiveSeven_stabilized_one_ne_zero_level`, `modFiveDiagAct`, `modFiveDiagAct_equivariant`,
  `modFiveDiagAct_fails_left_factor`, `no_single_group_action_both_diag_and_left_modFive`,
  `zero_up_eigenvalue_tower_isUpTowerSequence`, `zero_up_eigenvalue_obstructs_norm_stabilization`,
  `nonunit_five_int_up_obstructs_integral_stabilization`.
-/

@[expose] public section

open scoped TauCeti TensorProduct

namespace NumberTheory.Iwasawa.KatoSyntomic.SteinbergNormTower

/-! ### 1. Milnor $K_2$ Steinberg Symbol Calculus and DVR Cusp Tame Boundary Formulas -/

section MilnorKTwoCalculus
variable (F : Type*) [Field F]
/-- The $\mathbb{Z}$-bilinear degree-$2$ Milnor symbol map $([u], [v]) \mapsto \{u, v\}$. -/
noncomputable def milnorSymbolTwoBilin :
    Additive Fˣ →ₗ[ℤ] Additive Fˣ →ₗ[ℤ] TauCeti.MilnorKGroup F 2 :=
  AddMonoidHom.toIntLinearMap (AddMonoidHom.mk'
    (fun u => AddMonoidHom.toIntLinearMap (AddMonoidHom.mk'
      (fun v => TauCeti.milnorSymbolTwo F (Additive.toMul u) (Additive.toMul v))
      (fun _ _ => by rw [toMul_add, TauCeti.milnorSymbolTwo_mul_right])))
    (fun u₁ u₂ => LinearMap.ext fun v => by
      change TauCeti.milnorSymbolTwo F (Additive.toMul (u₁ + u₂)) (Additive.toMul v) =
        TauCeti.milnorSymbolTwo F (Additive.toMul u₁) (Additive.toMul v) +
          TauCeti.milnorSymbolTwo F (Additive.toMul u₂) (Additive.toMul v)
      rw [toMul_add, TauCeti.milnorSymbolTwo_mul_left]))
/-- Explicit unfolding of `milnorSymbolTwoBilin`. -/
theorem milnorSymbolTwoBilin_def (u v : Additive Fˣ) : milnorSymbolTwoBilin F u v =
    TauCeti.milnorSymbolTwo F (Additive.toMul u) (Additive.toMul v) := rfl
/-- Evaluation of `milnorSymbolTwoBilin` on additive unit avatars $([u], [v])$. -/
theorem milnorSymbolTwoBilin_apply (u v : Fˣ) :
    milnorSymbolTwoBilin F (Additive.ofMul u) (Additive.ofMul v) = TauCeti.milnorSymbolTwo F u v :=
  rfl
/-- Bimultiplicativity of $\{u, v\}$ in $K_2^{\mathrm{M}}(F)$ in both arguments. -/
theorem milnorSymbolTwo_bimul (u₁ u₂ v₁ v₂ : Fˣ) :
    TauCeti.milnorSymbolTwo F (u₁ * u₂) v₁ =
        TauCeti.milnorSymbolTwo F u₁ v₁ + TauCeti.milnorSymbolTwo F u₂ v₁ ∧
      TauCeti.milnorSymbolTwo F u₁ (v₁ * v₂) =
        TauCeti.milnorSymbolTwo F u₁ v₁ + TauCeti.milnorSymbolTwo F u₁ v₂ :=
  ⟨TauCeti.milnorSymbolTwo_mul_left F u₁ u₂ v₁, TauCeti.milnorSymbolTwo_mul_right F u₁ v₁ v₂⟩
/-- Left identity annihilation $\{1, v\} = 0$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_one_left (v : Fˣ) : TauCeti.milnorSymbolTwo F 1 v = 0 :=
  Multiplicative.ofAdd.injective ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_one_left v)
/-- Right identity annihilation $\{u, 1\} = 0$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_one_right (u : Fˣ) : TauCeti.milnorSymbolTwo F u 1 = 0 :=
  Multiplicative.ofAdd.injective ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_one_right u)
/-- Left inversion law $\{u^{-1}, v\} = -\{u, v\}$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_inv_left (u v : Fˣ) :
    TauCeti.milnorSymbolTwo F u⁻¹ v = -TauCeti.milnorSymbolTwo F u v :=
  Multiplicative.ofAdd.injective ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_inv_left u v)
/-- Right inversion law $\{u, v^{-1}\} = -\{u, v\}$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_inv_right (u v : Fˣ) :
    TauCeti.milnorSymbolTwo F u v⁻¹ = -TauCeti.milnorSymbolTwo F u v :=
  Multiplicative.ofAdd.injective ((TauCeti.isSteinbergSymbol_milnorSymbolTwo F).map_inv_right u v)
/-- Left natural-power law $\{u^n, v\} = n \cdot \{u, v\}$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_pow_left (u v : Fˣ) (n : ℕ) :
    TauCeti.milnorSymbolTwo F (u ^ n) v = n • TauCeti.milnorSymbolTwo F u v := by induction n with
  | zero => rw [pow_zero, zero_smul, milnorSymbolTwo_one_left]
  | succ _ ih => rw [pow_succ, TauCeti.milnorSymbolTwo_mul_left, ih, succ_nsmul]
/-- Right natural-power law $\{u, v^n\} = n \cdot \{u, v\}$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_pow_right (u v : Fˣ) (n : ℕ) :
    TauCeti.milnorSymbolTwo F u (v ^ n) = n • TauCeti.milnorSymbolTwo F u v := by induction n with
  | zero => rw [pow_zero, zero_smul, milnorSymbolTwo_one_right]
  | succ _ ih => rw [pow_succ, TauCeti.milnorSymbolTwo_mul_right, ih, succ_nsmul]
/-- Left integer-power law $\{u^m, v\} = m \cdot \{u, v\}$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_zpow_left (u v : Fˣ) (m : ℤ) :
    TauCeti.milnorSymbolTwo F (u ^ m) v = m • TauCeti.milnorSymbolTwo F u v := by cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, milnorSymbolTwo_pow_left]
  | negSucc n =>
    rw [zpow_negSucc, milnorSymbolTwo_inv_left, milnorSymbolTwo_pow_left, negSucc_zsmul]
/-- Right integer-power law $\{u, v^m\} = m \cdot \{u, v\}$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_zpow_right (u v : Fˣ) (m : ℤ) :
    TauCeti.milnorSymbolTwo F u (v ^ m) = m • TauCeti.milnorSymbolTwo F u v := by cases m with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast, natCast_zsmul, milnorSymbolTwo_pow_right]
  | negSucc n =>
    rw [zpow_negSucc, milnorSymbolTwo_inv_right, milnorSymbolTwo_pow_right, negSucc_zsmul]
/-- Swapping arguments negates a Milnor symbol: $\{v, u\} = -\{u, v\}$. -/
theorem milnorSymbolTwo_swap_eq_neg (u v : Fˣ) :
    TauCeti.milnorSymbolTwo F v u = -TauCeti.milnorSymbolTwo F u v :=
  eq_neg_of_add_eq_zero_right (TauCeti.milnorSymbolTwo_add_swap F u v)
/-- Skew-symmetry $\{u, v\} + \{v, u\} = 0$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_skew_symm (u v : Fˣ) :
    TauCeti.milnorSymbolTwo F u v + TauCeti.milnorSymbolTwo F v u = 0 :=
  TauCeti.milnorSymbolTwo_add_swap F u v
/-- Anti-diagonal relation $\{u, -u\} = 0$ in $K_2^{\mathrm{M}}(F)$. -/
theorem milnorSymbolTwo_anti_diag (u : Fˣ) : TauCeti.milnorSymbolTwo F u (-u) = 0 :=
  TauCeti.milnorSymbolTwo_neg_self F u
/-- Diagonal symbols in $K_2^{\mathrm{M}}(F)$ are $2$-torsion under $\mathbb{N}$-scaling. -/
theorem two_nsmul_milnorSymbolTwo_self (u : Fˣ) : (2 : ℕ) • TauCeti.milnorSymbolTwo F u u = 0 := by
  rw [TauCeti.milnorSymbolTwo_self F u, ← milnorSymbolTwo_pow_right]
  have hsq : (-1 : Fˣ) ^ 2 = 1 := Units.ext (by simp)
  rw [hsq, milnorSymbolTwo_one_right]
/-- Diagonal symbols in $K_2^{\mathrm{M}}(F)$ are $2$-torsion under $\mathbb{Z}$-scaling. -/
theorem two_zsmul_milnorSymbolTwo_self (u : Fˣ) : (2 : ℤ) • TauCeti.milnorSymbolTwo F u u = 0 :=
  (natCast_zsmul (TauCeti.milnorSymbolTwo F u u) 2).trans (two_nsmul_milnorSymbolTwo_self F u)
end MilnorKTwoCalculus

section CuspTameResidue
/-- A unit $u \in R^\times$ of a local ring $R$ is a principal cusp $1$-unit if $\bar{u} = 1$. -/
def IsCuspOneUnit (R : Type*) [CommRing R] [IsLocalRing R] (u : Rˣ) : Prop :=
  Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u = 1
/-- Explicit unfolding of `IsCuspOneUnit`. -/
theorem isCuspOneUnit_def (R : Type*) [CommRing R] [IsLocalRing R] (u : Rˣ) : IsCuspOneUnit R u =
    (Units.map (IsLocalRing.residue R : R →* IsLocalRing.ResidueField R) u = 1) := rfl
/-- `IsCuspOneUnit R u` holds if and only if $\mathrm{residue}_R(u) = 1$. -/
theorem isCuspOneUnit_iff_residue_eq_one {R : Type*} [CommRing R] [IsLocalRing R] (u : Rˣ) :
    IsCuspOneUnit R u ↔ IsLocalRing.residue R (u : R) = 1 := Units.ext_iff
namespace IsCuspOneUnit
variable {R : Type*} [CommRing R] [IsLocalRing R]
/-- The identity unit $1 \in R^\times$ is a principal cusp $1$-unit. -/
theorem one : IsCuspOneUnit R 1 := by rw [isCuspOneUnit_def, map_one]
/-- Principal cusp $1$-units are closed under multiplication. -/
theorem mul {u v : Rˣ} (hu : IsCuspOneUnit R u) (hv : IsCuspOneUnit R v) :
    IsCuspOneUnit R (u * v) := by
  rw [isCuspOneUnit_def] at hu hv ⊢
  rw [map_mul, hu, hv, mul_one]
/-- Principal cusp $1$-units are closed under inversion. -/
theorem inv {u : Rˣ} (hu : IsCuspOneUnit R u) : IsCuspOneUnit R u⁻¹ := by
  rw [isCuspOneUnit_def] at hu ⊢
  rw [map_inv, hu, inv_one]
/-- Principal cusp $1$-units are closed under arbitrary integer powers. -/
theorem zpow {u : Rˣ} (hu : IsCuspOneUnit R u) (m : ℤ) : IsCuspOneUnit R (u ^ m) := by
  rw [isCuspOneUnit_def] at hu ⊢
  rw [map_zpow, hu, one_zpow]
end IsCuspOneUnit
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]
/-- Over a DVR $R$, `TauCeti.milnorKTameHom` vanishes on pairs of DVR units. -/
theorem milnorKTameHom_units_map (u v : Rˣ) : TauCeti.milnorKTameHom R K (TauCeti.milnorSymbolTwo K
    (Units.map (algebraMap R K : R →* K) u) (Units.map (algebraMap R K : R →* K) v)) = 0 := by
  rw [TauCeti.milnorKTameHom_milnorSymbolTwo, TauCeti.tameSymbol_units_map, ofMul_one]
/-- Pairing a cusp $1$-unit $u \in R^\times$ on the left with any $f \in K^\times$ gives $0$. -/
theorem milnorKTameHom_cuspOneUnit_left {u : Rˣ} (hu : IsCuspOneUnit R u) (f : Kˣ) :
    TauCeti.milnorKTameHom R K
      (TauCeti.milnorSymbolTwo K (Units.map (algebraMap R K : R →* K) u) f) = 0 := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hπ : algebraMap R K ϖ ≠ 0 :=
    (map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hϖ.ne_zero
  obtain ⟨b, w, hfw⟩ :=
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hϖ f.ne_zero
  have hf_eq : f = Units.map (algebraMap R K : R →* K) w * Units.mk0 (algebraMap R K ϖ) hπ ^ b :=
    Units.ext (by simpa [Units.smul_def, Algebra.smul_def] using hfw)
  have hu_eq : Units.map (algebraMap R K : R →* K) u =
      Units.map (algebraMap R K : R →* K) u * Units.mk0 (algebraMap R K ϖ) hπ ^ (0 : ℤ) := by simp
  rw [TauCeti.milnorKTameHom_milnorSymbolTwo,
    TauCeti.tameSymbol_of_irreducible R K hϖ hπ hu_eq hf_eq]
  simp [show Units.map _ u = 1 from hu]
/-- Pairing any $f \in K^\times$ with a cusp $1$-unit $v \in R^\times$ on the right gives $0$. -/
theorem milnorKTameHom_cuspOneUnit_right (f : Kˣ) {v : Rˣ} (hv : IsCuspOneUnit R v) :
    TauCeti.milnorKTameHom R K
      (TauCeti.milnorSymbolTwo K f (Units.map (algebraMap R K : R →* K) v)) = 0 := by
  rw [milnorSymbolTwo_swap_eq_neg, map_neg, milnorKTameHom_cuspOneUnit_left R K hv f, neg_zero]
/-- **Kato's Cusp Tame Residue Formula** on $\{\pi^a \iota(u), \pi^b \iota(v)\}$. -/
theorem milnorKTameHom_zpow_irreducible_mul_units {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) (u v : Rˣ) (a b : ℤ) :
    TauCeti.milnorKTameHom R K (TauCeti.milnorSymbolTwo K
      (Units.mk0 (algebraMap R K ϖ) hπ ^ a * Units.map (algebraMap R K : R →* K) u)
      (Units.mk0 (algebraMap R K ϖ) hπ ^ b * Units.map (algebraMap R K : R →* K) v)) =
      (a * b) • Additive.ofMul (-1 : (IsLocalRing.ResidueField R)ˣ) +
        b • Additive.ofMul (Units.map (IsLocalRing.residue R : R →* _) u) -
        a • Additive.ofMul (Units.map (IsLocalRing.residue R : R →* _) v) := by
  set π : Kˣ := Units.mk0 (algebraMap R K ϖ) hπ
  have ha : π ^ a * Units.map (algebraMap R K : R →* K) u =
      Units.map (algebraMap R K : R →* K) u * π ^ a := mul_comm _ _
  have hb : π ^ b * Units.map (algebraMap R K : R →* K) v =
      Units.map (algebraMap R K : R →* K) v * π ^ b := mul_comm _ _
  rw [TauCeti.milnorKTameHom_milnorSymbolTwo, TauCeti.tameSymbol_of_irreducible R K hϖ hπ ha hb,
    ofMul_mul, ofMul_mul, ofMul_zpow, ofMul_zpow, ofMul_zpow, neg_zsmul, sub_eq_add_neg]
/-- For principal cusp $1$-units $u, v \in R^\times$, the tame residue reduces to $(a b)[-1]$. -/
theorem milnorKTameHom_zpow_irreducible_mul_cuspOneUnits {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) {u v : Rˣ} (hu : IsCuspOneUnit R u) (hv : IsCuspOneUnit R v)
    (a b : ℤ) : TauCeti.milnorKTameHom R K (TauCeti.milnorSymbolTwo K
      (Units.mk0 (algebraMap R K ϖ) hπ ^ a * Units.map (algebraMap R K : R →* K) u)
      (Units.mk0 (algebraMap R K ϖ) hπ ^ b * Units.map (algebraMap R K : R →* K) v)) =
      (a * b) • Additive.ofMul (-1 : (IsLocalRing.ResidueField R)ˣ) := by
  rw [milnorKTameHom_zpow_irreducible_mul_units R K hϖ hπ u v a b, show Units.map _ u = 1 from hu,
    show Units.map _ v = 1 from hv, ofMul_one, smul_zero, smul_zero, add_zero, sub_zero]
/-- For principal cusp $1$-units $u, v$ with `Even (a * b)`, the tame residue vanishes. -/
theorem milnorKTameHom_zpow_irreducible_mul_cuspOneUnits_of_even {ϖ : R} (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ ≠ 0) {u v : Rˣ} (hu : IsCuspOneUnit R u) (hv : IsCuspOneUnit R v)
    {a b : ℤ} (hab : Even (a * b)) : TauCeti.milnorKTameHom R K (TauCeti.milnorSymbolTwo K
      (Units.mk0 (algebraMap R K ϖ) hπ ^ a * Units.map (algebraMap R K : R →* K) u)
      (Units.mk0 (algebraMap R K ϖ) hπ ^ b * Units.map (algebraMap R K : R →* K) v)) = 0 := by
  rw [milnorKTameHom_zpow_irreducible_mul_cuspOneUnits R K hϖ hπ hu hv a b]
  obtain ⟨k, hk⟩ := hab
  have htwo : a * b = k * 2 := by omega
  have hsq : (-1 : (IsLocalRing.ResidueField R)ˣ) ^ (2 : ℤ) = 1 := Units.ext (by simp)
  rw [htwo, mul_smul, ← ofMul_zpow, hsq, ofMul_one, smul_zero]
end CuspTameResidue

/-! ### 2. Kato's $(c, d)$-Beilinson--Siegel Symbol Cancellation Theorem (Kato 2004, Prop. 2.4) -/

section EquivariantDef
variable (G₁ G₂ : Type*) {R M₁ M₂ K : Type*} [CommRing R] [Group G₁] [Group G₂]
  [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁]
  [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂]
  [AddCommGroup K] [Module R K] [DistribMulAction (G₁ × G₂) K]
/-- A bilinear symbol map $B : M_1 \to_R M_2 \to_R K$ is $(G_1 \times G_2)$-equivariant. -/
def IsDiamondEquivariantSymbol (B : M₁ →ₗ[R] M₂ →ₗ[R] K) : Prop :=
  ∀ (g₁ : G₁) (g₂ : G₂) (x : M₁) (y : M₂), (g₁, g₂) • B x y = B (g₁ • x) (g₂ • y)
/-- Explicit unfolding of `IsDiamondEquivariantSymbol`. -/
theorem isDiamondEquivariantSymbol_def (B : M₁ →ₗ[R] M₂ →ₗ[R] K) :
    IsDiamondEquivariantSymbol G₁ G₂ B =
      (∀ (g₁ : G₁) (g₂ : G₂) (x : M₁) (y : M₂), (g₁, g₂) • B x y = B (g₁ • x) (g₂ • y)) := rfl
end EquivariantDef
/-- $R$-linear action endomorphism $x \mapsto g \cdot x$ induced by a monoid element $g \in G$. -/
def groupElemLin (R M : Type*) {G : Type*} [Semiring R] [Monoid G] [AddCommMonoid M] [Module R M]
    [DistribMulAction G M] [SMulCommClass G R M] (g : G) : M →ₗ[R] M where
  toFun := (g • ·)
  map_add' := smul_add g
  map_smul' := smul_comm g
section SmoothingOp
variable (R M : Type*) {G : Type*} [CommRing R] [Monoid G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]
/-- The $R$-linear **Siegel smoothing operator** $\alpha \cdot \mathrm{id}_M - g : M \to_R M$. -/
def siegelSmoothingOp (α : R) (g : G) : M →ₗ[R] M := α • LinearMap.id - groupElemLin R M g
/-- Operator unfolding of `siegelSmoothingOp`. -/
theorem siegelSmoothingOp_def (α : R) (g : G) :
    siegelSmoothingOp R M α g = α • LinearMap.id - groupElemLin R M g := rfl
/-- Pointwise evaluation of `siegelSmoothingOp`. -/
theorem siegelSmoothingOp_apply (α : R) (g : G) (x : M) :
    siegelSmoothingOp R M α g x = α • x - g • x := rfl
private lemma siegelSmoothingOp_comm_of_mul_comm (α α' : R) {g g' : G} (hgg : g' * g = g * g') :
    (siegelSmoothingOp R M α' g').comp (siegelSmoothingOp R M α g) =
      (siegelSmoothingOp R M α g).comp (siegelSmoothingOp R M α' g') := by
  ext x
  simp only [LinearMap.comp_apply, siegelSmoothingOp_apply, smul_sub, smul_smul,
    smul_comm g' α, smul_comm g α', hgg, mul_comm α' α]
  abel
end SmoothingOp
section LeftDiamondOp
variable (R G₂ K : Type*) {G₁ : Type*} [CommRing R] [Group G₁] [Group G₂] [AddCommGroup K]
  [Module R K] [DistribMulAction (G₁ × G₂) K] [SMulCommClass (G₁ × G₂) R K]
/-- First-factor diamond smoothing operator $\alpha_c \cdot \mathrm{id}_K - (c, 1) : K \to_R K$. -/
def leftDiamondSmoothingOp (α_c : R) (c : G₁) : K →ₗ[R] K := siegelSmoothingOp R K α_c (c, (1 : G₂))
/-- Unfolding of `leftDiamondSmoothingOp` via `siegelSmoothingOp`. -/
theorem leftDiamondSmoothingOp_def (α_c : R) (c : G₁) :
    leftDiamondSmoothingOp R G₂ K α_c c = siegelSmoothingOp R K α_c (c, (1 : G₂)) := rfl
/-- Pointwise evaluation of `leftDiamondSmoothingOp`. -/
theorem leftDiamondSmoothingOp_apply (α_c : R) (c : G₁) (z : K) :
    leftDiamondSmoothingOp R G₂ K α_c c z = α_c • z - (c, (1 : G₂)) • z := rfl
end LeftDiamondOp
section RightDiamondOp
variable (R G₁ K : Type*) {G₂ : Type*} [CommRing R] [Group G₁] [Group G₂] [AddCommGroup K]
  [Module R K] [DistribMulAction (G₁ × G₂) K] [SMulCommClass (G₁ × G₂) R K]
/-- Second-factor diamond smoothing operator $\beta_d \cdot \mathrm{id}_K - (1, d) : K \to_R K$. -/
def rightDiamondSmoothingOp (β_d : R) (d : G₂) : K →ₗ[R] K :=
  siegelSmoothingOp R K β_d ((1 : G₁), d)
/-- Unfolding of `rightDiamondSmoothingOp` via `siegelSmoothingOp`. -/
theorem rightDiamondSmoothingOp_def (β_d : R) (d : G₂) :
    rightDiamondSmoothingOp R G₁ K β_d d = siegelSmoothingOp R K β_d ((1 : G₁), d) := rfl
/-- Pointwise evaluation of `rightDiamondSmoothingOp`. -/
theorem rightDiamondSmoothingOp_apply (β_d : R) (d : G₂) (z : K) :
    rightDiamondSmoothingOp R G₁ K β_d d z = β_d • z - ((1 : G₁), d) • z := rfl
end RightDiamondOp
section SmoothedSiegelPairDef
variable {R G₁ G₂ M₁ M₂ K : Type*} [CommRing R] [Group G₁] [Group G₂]
  [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁]
  [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂] [AddCommGroup K] [Module R K]
/-- Kato's **$(c, d)$-smoothed Siegel pair** $B(\alpha_c x - c \cdot x, \beta_d y - d \cdot y)$. -/
def smoothedSiegelPair (B : M₁ →ₗ[R] M₂ →ₗ[R] K) (c : G₁) (α_c : R) (d : G₂) (β_d : R)
    (x : M₁) (y : M₂) : K := B (α_c • x - c • x) (β_d • y - d • y)
/-- Explicit unfolding of `smoothedSiegelPair`. -/
theorem smoothedSiegelPair_def (B : M₁ →ₗ[R] M₂ →ₗ[R] K) (c : G₁) (α_c : R) (d : G₂) (β_d : R)
    (x : M₁) (y : M₂) :
    smoothedSiegelPair B c α_c d β_d x y = B (α_c • x - c • x) (β_d • y - d • y) := rfl
end SmoothedSiegelPairDef
/-- Two Siegel smoothing operators commute on any module over a commutative group $G$. -/
theorem siegelSmoothingOp_comm (R M : Type*) {G : Type*} [CommRing R] [CommGroup G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M] (α α' : R)
    (g g' : G) : (siegelSmoothingOp R M α' g').comp (siegelSmoothingOp R M α g) =
      (siegelSmoothingOp R M α g).comp (siegelSmoothingOp R M α' g') :=
  siegelSmoothingOp_comm_of_mul_comm R M α α' (mul_comm g' g)
/-- Left $(c, 1)$-smoothing and right $(1, d)$-smoothing commute on $K$. -/
theorem leftDiamondSmoothingOp_rightDiamondSmoothingOp_comm (R K : Type*) {G₁ G₂ : Type*}
    [CommRing R] [Group G₁] [Group G₂] [AddCommGroup K] [Module R K]
    [DistribMulAction (G₁ × G₂) K] [SMulCommClass (G₁ × G₂) R K] (α_c : R) (c : G₁) (β_d : R)
    (d : G₂) : (leftDiamondSmoothingOp R G₂ K α_c c).comp (rightDiamondSmoothingOp R G₁ K β_d d) =
      (rightDiamondSmoothingOp R G₁ K β_d d).comp (leftDiamondSmoothingOp R G₂ K α_c c) := by
  rw [leftDiamondSmoothingOp_def, rightDiamondSmoothingOp_def]
  exact siegelSmoothingOp_comm_of_mul_comm R K β_d α_c (Prod.ext (by simp) (by simp))
namespace IsDiamondEquivariantSymbol
section FactorAction
variable {R G₁ G₂ M₁ M₂ K : Type*} [CommRing R] [Group G₁] [Group G₂]
  [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁]
  [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂]
  [AddCommGroup K] [Module R K] [DistribMulAction (G₁ × G₂) K] {B : M₁ →ₗ[R] M₂ →ₗ[R] K}
/-- First-factor diamond action $(c, 1)$ moves into the first slot of $B$. -/
theorem smul_left_one (hB : IsDiamondEquivariantSymbol G₁ G₂ B) (c : G₁) (x : M₁) (y : M₂) :
    (c, (1 : G₂)) • B x y = B (c • x) y := by rw [hB c 1 x y, one_smul]
/-- Second-factor diamond action $(1, d)$ moves into the second slot of $B$. -/
theorem smul_one_right (hB : IsDiamondEquivariantSymbol G₁ G₂ B) (d : G₂) (x : M₁) (y : M₂) :
    ((1 : G₁), d) • B x y = B x (d • y) := by rw [hB 1 d x y, one_smul]
end FactorAction
section LinearIntertwining
variable {R G₁ G₂ M₁ M₂ K : Type*} [CommRing R] [Group G₁] [Group G₂]
  [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁]
  [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂]
  [AddCommGroup K] [Module R K] [DistribMulAction (G₁ × G₂) K] [SMulCommClass (G₁ × G₂) R K]
  {B : M₁ →ₗ[R] M₂ →ₗ[R] K}
/-- Intertwining of `leftDiamondSmoothingOp` with the first argument of $B$. -/
theorem leftDiamondSmoothingOp_bilin (hB : IsDiamondEquivariantSymbol G₁ G₂ B) (α_c : R) (c : G₁)
    (x : M₁) (y : M₂) : leftDiamondSmoothingOp R G₂ K α_c c (B x y) = B (α_c • x - c • x) y := by
  rw [leftDiamondSmoothingOp_apply, hB.smul_left_one, B.map_sub, LinearMap.sub_apply, B.map_smul,
    LinearMap.smul_apply]
/-- Intertwining of `rightDiamondSmoothingOp` with the second argument of $B$. -/
theorem rightDiamondSmoothingOp_bilin (hB : IsDiamondEquivariantSymbol G₁ G₂ B) (β_d : R) (d : G₂)
    (x : M₁) (y : M₂) : rightDiamondSmoothingOp R G₁ K β_d d (B x y) = B x (β_d • y - d • y) := by
  rw [rightDiamondSmoothingOp_apply, hB.smul_one_right, (B x).map_sub, (B x).map_smul]
/-- Operator factorization of `smoothedSiegelPair`. -/
theorem smoothedSiegelPair_eq_diamond_ops (hB : IsDiamondEquivariantSymbol G₁ G₂ B) (c : G₁)
    (α_c : R) (d : G₂) (β_d : R) (x : M₁) (y : M₂) : smoothedSiegelPair B c α_c d β_d x y =
      leftDiamondSmoothingOp R G₂ K α_c c (rightDiamondSmoothingOp R G₁ K β_d d (B x y)) := by
  rw [hB.rightDiamondSmoothingOp_bilin, hB.leftDiamondSmoothingOp_bilin, smoothedSiegelPair_def]
end LinearIntertwining
end IsDiamondEquivariantSymbol
section CommutativeCancellation
variable {R G₁ G₂ M₁ M₂ K : Type*} [CommRing R] [CommGroup G₁] [CommGroup G₂]
  [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁] [SMulCommClass G₁ R M₁]
  [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂] [SMulCommClass G₂ R M₂]
  [AddCommGroup K] [Module R K] [DistribMulAction (G₁ × G₂) K] [SMulCommClass (G₁ × G₂) R K]
/-- **Kato's $(c, d)$-Beilinson--Siegel Symbol Cancellation Theorem** (Kato 2004, Prop. 2.4). -/
theorem smoothedSiegelPair_comm_cancellation {B : M₁ →ₗ[R] M₂ →ₗ[R] K}
    (hB : IsDiamondEquivariantSymbol G₁ G₂ B) (c c' : G₁) (α_c α_c' : R) (d d' : G₂) (β_d β_d' : R)
    (x : M₁) (y : M₂) :
    leftDiamondSmoothingOp R G₂ K α_c' c'
      (rightDiamondSmoothingOp R G₁ K β_d' d' (smoothedSiegelPair B c α_c d β_d x y)) =
    leftDiamondSmoothingOp R G₂ K α_c c
      (rightDiamondSmoothingOp R G₁ K β_d d (smoothedSiegelPair B c' α_c' d' β_d' x y)) := by
  rw [smoothedSiegelPair_def, smoothedSiegelPair_def, hB.rightDiamondSmoothingOp_bilin,
    hB.leftDiamondSmoothingOp_bilin, hB.rightDiamondSmoothingOp_bilin,
    hB.leftDiamondSmoothingOp_bilin]
  have hx : α_c' • (α_c • x - c • x) - c' • (α_c • x - c • x) =
      α_c • (α_c' • x - c' • x) - c • (α_c' • x - c' • x) := by
    simpa only [LinearMap.comp_apply, siegelSmoothingOp_apply] using
      LinearMap.congr_fun (siegelSmoothingOp_comm R M₁ α_c α_c' c c') x
  have hy : β_d' • (β_d • y - d • y) - d' • (β_d • y - d • y) =
      β_d • (β_d' • y - d' • y) - d • (β_d' • y - d' • y) := by
    simpa only [LinearMap.comp_apply, siegelSmoothingOp_apply] using
      LinearMap.congr_fun (siegelSmoothingOp_comm R M₂ β_d β_d' d d') y
  rw [hx, hy]
/-- Composite-endomorphism formulation of Kato's $(c, d) \leftrightarrow (c', d')$ cancellation. -/
theorem smoothedSiegelPair_comp_cancellation {B : M₁ →ₗ[R] M₂ →ₗ[R] K}
    (hB : IsDiamondEquivariantSymbol G₁ G₂ B) (c c' : G₁) (α_c α_c' : R) (d d' : G₂) (β_d β_d' : R)
    (x : M₁) (y : M₂) :
    ((leftDiamondSmoothingOp R G₂ K α_c' c').comp (rightDiamondSmoothingOp R G₁ K β_d' d'))
      (smoothedSiegelPair B c α_c d β_d x y) =
    ((leftDiamondSmoothingOp R G₂ K α_c c).comp (rightDiamondSmoothingOp R G₁ K β_d d))
      (smoothedSiegelPair B c' α_c' d' β_d' x y) :=
  smoothedSiegelPair_comm_cancellation hB c c' α_c α_c' d d' β_d β_d' x y
/-- **Unsmoothed Independence Corollary**: $e_{c, d}^{-1}({}_{c, d} z_B(x, y))$ is $(c, d)$-free. -/
theorem smoothedSiegelPair_inv_eq_of_linearEquiv {B : M₁ →ₗ[R] M₂ →ₗ[R] K}
    (hB : IsDiamondEquivariantSymbol G₁ G₂ B) (c c' : G₁) (α_c α_c' : R) (d d' : G₂) (β_d β_d' : R)
    (e e' : K ≃ₗ[R] K) (he : e.toLinearMap =
      (leftDiamondSmoothingOp R G₂ K α_c c).comp (rightDiamondSmoothingOp R G₁ K β_d d))
    (he' : e'.toLinearMap =
      (leftDiamondSmoothingOp R G₂ K α_c' c').comp (rightDiamondSmoothingOp R G₁ K β_d' d'))
    (x : M₁) (y : M₂) : e.symm (smoothedSiegelPair B c α_c d β_d x y) =
      e'.symm (smoothedSiegelPair B c' α_c' d' β_d' x y) := by
  have hcomm_pt (w : K) : e (e' w) = e' (e w) := by
    change e.toLinearMap (e'.toLinearMap w) = e'.toLinearMap (e.toLinearMap w)
    rw [he, he']
    simp only [LinearMap.comp_apply]
    have h1 := LinearMap.congr_fun
      (leftDiamondSmoothingOp_rightDiamondSmoothingOp_comm R K α_c' c' β_d d)
      (rightDiamondSmoothingOp R G₁ K β_d' d' w)
    have h2 := LinearMap.congr_fun
      (siegelSmoothingOp_comm R K α_c' α_c (c', (1 : G₂)) (c, (1 : G₂)))
      (rightDiamondSmoothingOp R G₁ K β_d d (rightDiamondSmoothingOp R G₁ K β_d' d' w))
    have h3 := LinearMap.congr_fun (siegelSmoothingOp_comm R K β_d' β_d ((1 : G₁), d') (1, d)) w
    have h4 := LinearMap.congr_fun
      (leftDiamondSmoothingOp_rightDiamondSmoothingOp_comm R K α_c c β_d' d')
      (rightDiamondSmoothingOp R G₁ K β_d d w)
    simp only [LinearMap.comp_apply] at h1 h2 h3 h4
    rw [← leftDiamondSmoothingOp_def, ← leftDiamondSmoothingOp_def] at h2
    rw [← rightDiamondSmoothingOp_def, ← rightDiamondSmoothingOp_def] at h3
    rw [← h1, h2, h3, h4]
  apply e'.injective
  apply e.injective
  rw [hcomm_pt, e.apply_symm_apply, e'.apply_symm_apply]
  change e'.toLinearMap (smoothedSiegelPair B c α_c d β_d x y) =
    e.toLinearMap (smoothedSiegelPair B c' α_c' d' β_d' x y)
  rw [he, he']
  exact smoothedSiegelPair_comp_cancellation hB c c' α_c α_c' d d' β_d β_d' x y
end CommutativeCancellation

/-! ### 3. Projective $p$-Power Norm Towers and $U_p$-Ordinary Stabilization (Kato Thm. 2.6) -/

section NormCompatibleDefs
variable (R : Type*) [CommRing R] (K : ℕ → Type*) [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]
/-- The **norm-compatible projective-limit submodule** $\varprojlim_{N_n} K_n$. -/
def normCompatibleSubmodule (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) : Submodule R (∀ n : ℕ, K n) where
  carrier := {z | ∀ n : ℕ, N n (z (n + 1)) = z n}
  zero_mem' n := map_zero (N n)
  add_mem' {_ _} hx hy n := by rw [Pi.add_apply, map_add, hx n, hy n, Pi.add_apply]
  smul_mem' r {_} hx n := by rw [Pi.smul_apply, map_smul, hx n, Pi.smul_apply]
/-- Canonical level-$n$ $R$-linear projection $\mathrm{pr}_n : \varprojlim_{N_k} K_k \to_R K_n$. -/
def normLimitProj (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (n : ℕ) :
    normCompatibleSubmodule R K N →ₗ[R] K n :=
  (LinearMap.proj n).comp (normCompatibleSubmodule R K N).subtype
end NormCompatibleDefs

section ProjectiveNormTower
variable {R : Type*} [CommRing R] {K : ℕ → Type*} [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)]
/-- The $d$-step composite norm homomorphism $N_{m, m+d} : K_{m+d} \to_R K_m$. -/
def iteratedNormAdd (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (m : ℕ) : ∀ d : ℕ, K (m + d) →ₗ[R] K m
  | 0 => LinearMap.id
  | d + 1 => (iteratedNormAdd N m d).comp (N (m + d))
/-- Zero-step iterated norm is the identity map on $K_m$. -/
@[scoped simp] theorem iteratedNormAdd_zero (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (m : ℕ) :
    iteratedNormAdd N m 0 = LinearMap.id := rfl
/-- Step recursion $N_{m, m+d+1} = N_{m, m+d} \circ N_{m+d}$ for `iteratedNormAdd`. -/
@[scoped simp] theorem iteratedNormAdd_succ (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (m d : ℕ) :
    iteratedNormAdd N m (d + 1) = (iteratedNormAdd N m d).comp (N (m + d)) := rfl
/-- Membership criterion for `normCompatibleSubmodule`. -/
theorem mem_normCompatibleSubmodule_iff (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (z : ∀ n : ℕ, K n) :
    z ∈ normCompatibleSubmodule R K N ↔ ∀ n : ℕ, N n (z (n + 1)) = z n := Iff.rfl
/-- Pointwise evaluation of `normLimitProj`. -/
theorem normLimitProj_apply (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (n : ℕ)
    (z : normCompatibleSubmodule R K N) : normLimitProj R K N n z = z.1 n := rfl
/-- Compatibility of `normLimitProj` with `N`: $N_n \circ \mathrm{pr}_{n+1} = \mathrm{pr}_n$. -/
theorem normStep_comp_normLimitProj (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (n : ℕ) :
    (N n).comp (normLimitProj R K N (n + 1)) = normLimitProj R K N n := LinearMap.ext fun z => z.2 n
/-- Every norm-compatible sequence is invariant under all $d$-step composite norms. -/
theorem iteratedNormAdd_eq_of_mem_normCompatibleSubmodule {N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n}
    {z : ∀ n : ℕ, K n} (hz : z ∈ normCompatibleSubmodule R K N) (m d : ℕ) :
    iteratedNormAdd N m d (z (m + d)) = z m := by induction d with
  | zero => rfl
  | succ k ih =>
    rw [iteratedNormAdd_succ, LinearMap.comp_apply]
    change iteratedNormAdd N m k (N (m + k) (z ((m + k) + 1))) = z m
    rw [hz (m + k), ih]
/-- Intertwining of `iteratedNormAdd` with levelwise operators $U_p$ commuting with $N_n$. -/
theorem iteratedNormAdd_comp_up (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (U_p : ∀ n : ℕ, K n →ₗ[R] K n)
    (hcomm : ∀ n : ℕ, (N n).comp (U_p (n + 1)) = (U_p n).comp (N n)) (m d : ℕ) :
    (iteratedNormAdd N m d).comp (U_p (m + d)) = (U_p m).comp (iteratedNormAdd N m d) := by
  induction d with
  | zero => exact LinearMap.ext fun _ => rfl
  | succ k ih =>
    ext x
    change iteratedNormAdd N m k (N (m + k) (U_p (m + k + 1) x)) =
      U_p m (iteratedNormAdd N m k (N (m + k) x))
    have hc := LinearMap.congr_fun (hcomm (m + k)) x
    have hi := LinearMap.congr_fun ih (N (m + k) x)
    simp only [LinearMap.comp_apply] at hc hi
    rw [hc, hi]
/-- The **unramified Hecke Euler operator** $\mathrm{id}_{K_0} - T_p + p \cdot \sigma_p$. -/
def unramifiedEulerOperator {K₀ : Type*} [AddCommGroup K₀] [Module R K₀]
    (T_p σ_p : K₀ →ₗ[R] K₀) (p : ℕ) : K₀ →ₗ[R] K₀ := LinearMap.id - T_p + (p : R) • σ_p
/-- Operator unfolding of `unramifiedEulerOperator`. -/
theorem unramifiedEulerOperator_def {K₀ : Type*} [AddCommGroup K₀] [Module R K₀]
    (T_p σ_p : K₀ →ₗ[R] K₀) (p : ℕ) :
    unramifiedEulerOperator T_p σ_p p = LinearMap.id - T_p + (p : R) • σ_p := rfl
/-- Pointwise evaluation of `unramifiedEulerOperator`. -/
theorem unramifiedEulerOperator_apply {K₀ : Type*} [AddCommGroup K₀] [Module R K₀]
    (T_p σ_p : K₀ →ₗ[R] K₀) (p : ℕ) (z₀ : K₀) :
    unramifiedEulerOperator T_p σ_p p z₀ = z₀ - T_p z₀ + p • σ_p z₀ := by
  simp only [unramifiedEulerOperator_def, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.id_apply, LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
/-- Quadratic Satake factorization of `unramifiedEulerOperator` on a Hecke eigenclass $z_0$. -/
theorem unramifiedEulerOperator_eigen_factorization {K₀ : Type*} [AddCommGroup K₀] [Module R K₀]
    (T_p σ_p : K₀ →ₗ[R] K₀) (p : ℕ) {z₀ : K₀} {α_p β_p : R} (hT : T_p z₀ = (α_p + β_p) • z₀)
    (hσ : (p : R) • σ_p z₀ = (α_p * β_p) • z₀) :
    unramifiedEulerOperator T_p σ_p p z₀ = ((1 - α_p) * (1 - β_p)) • z₀ := by
  rw [unramifiedEulerOperator_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.smul_apply, hT, hσ]
  have hring : (1 - α_p) * (1 - β_p) = 1 - (α_p + β_p) + α_p * β_p := by ring
  rw [hring]
  simp only [add_smul, sub_smul, one_smul]
/-- A sequence $z$ is a **$U_p$-tower sequence** if $N_n(z_{n+1}) = U_{p, n}(z_n)$ for all $n$. -/
def IsUpTowerSequence (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (U_p : ∀ n : ℕ, K n →ₗ[R] K n)
    (z : ∀ n : ℕ, K n) : Prop := ∀ n : ℕ, N n (z (n + 1)) = U_p n (z n)
/-- Explicit unfolding of `IsUpTowerSequence`. -/
theorem isUpTowerSequence_def (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (U_p : ∀ n : ℕ, K n →ₗ[R] K n)
    (z : ∀ n : ℕ, K n) :
    IsUpTowerSequence N U_p z = (∀ n : ℕ, N n (z (n + 1)) = U_p n (z n)) := rfl
/-- Multi-step $U_p^d$ transition law: $N_{m, m+d}(z_{m+d}) = (U_{p, m}^d)(z_m)$. -/
theorem IsUpTowerSequence.iteratedNormAdd_eq_up_pow {N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n}
    {U_p : ∀ n : ℕ, K n →ₗ[R] K n} {z : ∀ n : ℕ, K n} (hz : IsUpTowerSequence N U_p z)
    (hcomm : ∀ n : ℕ, (N n).comp (U_p (n + 1)) = (U_p n).comp (N n)) (m d : ℕ) :
    iteratedNormAdd N m d (z (m + d)) = ((U_p m ^ d : Module.End R (K m)) (z m)) := by
  induction d with
  | zero => rfl
  | succ k ih =>
    rw [iteratedNormAdd_succ, LinearMap.comp_apply]
    change iteratedNormAdd N m k (N (m + k) (z ((m + k) + 1))) =
      ((U_p m ^ (k + 1) : Module.End R (K m)) (z m))
    rw [hz (m + k)]
    have hstep := LinearMap.congr_fun (iteratedNormAdd_comp_up N U_p hcomm m k) (z (m + k))
    simp only [LinearMap.comp_apply] at hstep
    rw [hstep, ih, pow_succ']
    rfl
/-- **Kato zeta tower sequence** (Kato 2004, Thm. 2.6): Euler step at $0$, $U_p$-steps above. -/
def IsKatoZetaTowerSequence (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (T_p σ_p : K 0 →ₗ[R] K 0) (p : ℕ)
    (U_p : ∀ n : ℕ, K n →ₗ[R] K n) (z : ∀ n : ℕ, K n) : Prop :=
  N 0 (z 1) = unramifiedEulerOperator T_p σ_p p (z 0) ∧
    ∀ n : ℕ, N (n + 1) (z (n + 2)) = U_p (n + 1) (z (n + 1))
/-- Explicit unfolding of `IsKatoZetaTowerSequence`. -/
theorem isKatoZetaTowerSequence_def (N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n) (T_p σ_p : K 0 →ₗ[R] K 0)
    (p : ℕ) (U_p : ∀ n : ℕ, K n →ₗ[R] K n) (z : ∀ n : ℕ, K n) :
    IsKatoZetaTowerSequence N T_p σ_p p U_p z =
      (N 0 (z 1) = unramifiedEulerOperator T_p σ_p p (z 0) ∧
        ∀ n : ℕ, N (n + 1) (z (n + 2)) = U_p (n + 1) (z (n + 1))) := rfl
/-- **Ordinary $U_p$-stabilized sequence** $(\alpha_p^{-1})^n \cdot z_n$. -/
def ordinaryStabilizedSeq (α_p : Rˣ) (z : ∀ n : ℕ, K n) (n : ℕ) : K n :=
  (((α_p⁻¹ : Rˣ) ^ n : Rˣ) : R) • z n
/-- Pointwise evaluation of `ordinaryStabilizedSeq`. -/
theorem ordinaryStabilizedSeq_apply (α_p : Rˣ) (z : ∀ n : ℕ, K n) (n : ℕ) :
    ordinaryStabilizedSeq α_p z n = (((α_p⁻¹ : Rˣ) ^ n : Rˣ) : R) • z n := rfl
/-- At level $0$, `ordinaryStabilizedSeq` preserves $z_0$. -/
@[scoped simp] theorem ordinaryStabilizedSeq_zero (α_p : Rˣ) (z : ∀ n : ℕ, K n) :
    ordinaryStabilizedSeq α_p z 0 = z 0 := by
  rw [ordinaryStabilizedSeq_apply, pow_zero, Units.val_one, one_smul]
/-- **Ordinary $U_p$-Stabilization Theorem**: invertible $\alpha_p \in R^\times$ stabilizes $z$. -/
theorem ordinaryStabilizedSeq_mem_normCompatibleSubmodule {N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n}
    {U_p : ∀ n : ℕ, K n →ₗ[R] K n} {z : ∀ n : ℕ, K n} (hz : IsUpTowerSequence N U_p z) (α_p : Rˣ)
    (heig : ∀ n : ℕ, U_p n (z n) = (α_p : R) • z n) :
    ordinaryStabilizedSeq α_p z ∈ normCompatibleSubmodule R K N := by
  rw [mem_normCompatibleSubmodule_iff]
  intro n
  rw [ordinaryStabilizedSeq_apply, ordinaryStabilizedSeq_apply, map_smul, hz n, heig n, smul_smul]
  have hunit : (((α_p⁻¹ : Rˣ) ^ (n + 1) : Rˣ) : R) * (α_p : R) = (((α_p⁻¹ : Rˣ) ^ n : Rˣ) : R) := by
    rw [pow_succ, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  rw [hunit]
/-- **Kato Euler-stabilized sequence** on all levels $n \ge 0$. -/
def katoStabilizedSeq (T_p σ_p : K 0 →ₗ[R] K 0) (p : ℕ) (α_p : Rˣ) (z : ∀ n : ℕ, K n) :
    ∀ n : ℕ, K n
  | 0 => ((α_p⁻¹ : Rˣ) : R) • unramifiedEulerOperator T_p σ_p p (z 0)
  | n + 1 => (((α_p⁻¹ : Rˣ) ^ (n + 1) : Rˣ) : R) • z (n + 1)
/-- Level-$0$ evaluation of `katoStabilizedSeq`. -/
@[scoped simp] theorem katoStabilizedSeq_zero (T_p σ_p : K 0 →ₗ[R] K 0) (p : ℕ) (α_p : Rˣ)
    (z : ∀ n : ℕ, K n) : katoStabilizedSeq T_p σ_p p α_p z 0 =
      ((α_p⁻¹ : Rˣ) : R) • unramifiedEulerOperator T_p σ_p p (z 0) := rfl
/-- Positive-level evaluation of `katoStabilizedSeq`. -/
@[scoped simp] theorem katoStabilizedSeq_succ (T_p σ_p : K 0 →ₗ[R] K 0) (p : ℕ) (α_p : Rˣ)
    (z : ∀ n : ℕ, K n) (n : ℕ) : katoStabilizedSeq T_p σ_p p α_p z (n + 1) =
      (((α_p⁻¹ : Rˣ) ^ (n + 1) : Rˣ) : R) • z (n + 1) := rfl
/-- **Kato Zeta Tower Stabilization Theorem** into `normCompatibleSubmodule`. -/
theorem katoStabilizedSeq_mem_normCompatibleSubmodule {N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n}
    {T_p σ_p : K 0 →ₗ[R] K 0} {p : ℕ} {U_p : ∀ n : ℕ, K n →ₗ[R] K n} {z : ∀ n : ℕ, K n}
    (hz : IsKatoZetaTowerSequence N T_p σ_p p U_p z) (α_p : Rˣ)
    (heig : ∀ n : ℕ, U_p (n + 1) (z (n + 1)) = (α_p : R) • z (n + 1)) :
    katoStabilizedSeq T_p σ_p p α_p z ∈ normCompatibleSubmodule R K N := by
  rw [mem_normCompatibleSubmodule_iff]
  intro n
  cases n with
  | zero => rw [katoStabilizedSeq_succ, katoStabilizedSeq_zero, pow_one, map_smul, hz.1]
  | succ k =>
    rw [katoStabilizedSeq_succ, katoStabilizedSeq_succ, map_smul, hz.2 k, heig k, smul_smul]
    have hunit : (((α_p⁻¹ : Rˣ) ^ (k + 2) : Rˣ) : R) * (α_p : R) =
        (((α_p⁻¹ : Rˣ) ^ (k + 1) : Rˣ) : R) := by
      rw [pow_succ, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
    rw [hunit]
/-- Factored Euler-product evaluation of `katoStabilizedSeq` at level $0$ on a Hecke eigenclass. -/
theorem katoStabilizedSeq_zero_eigen_factorization (T_p σ_p : K 0 →ₗ[R] K 0) (p : ℕ) (α_p : Rˣ)
    (β_p : R) (z : ∀ n : ℕ, K n) (hT : T_p (z 0) = ((α_p : R) + β_p) • z 0)
    (hσ : (p : R) • σ_p (z 0) = ((α_p : R) * β_p) • z 0) : katoStabilizedSeq T_p σ_p p α_p z 0 =
      (((α_p⁻¹ : Rˣ) : R) * ((1 - (α_p : R)) * (1 - β_p))) • z 0 := by
  rw [katoStabilizedSeq_zero, unramifiedEulerOperator_eigen_factorization T_p σ_p p hT hσ,
    smul_smul]
end ProjectiveNormTower

/-! ### 4. Concrete Producers in $K_2^{\mathrm{M}}(\mathbb{Q})$ and $\mathbb{Z}_{(p)}^\times$ -/

section RatMilnorProducers
private lemma int_prime_irreducible_atPrime (p : ℕ) [Fact (Nat.Prime p)] :
    Irreducible (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) (p : ℤ)) := by
  rw [IsDiscreteValuationRing.irreducible_iff_uniformizer,
    ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
private lemma residue_algebraMap_int_eq_one_iff (p : ℕ) [Fact (Nat.Prime p)] (m : ℤ) :
    IsLocalRing.residue (Localization.AtPrime (Ideal.span {(p : ℤ)}))
      (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) m) = 1 ↔
      (p : ℤ) ∣ (m - 1) := by
  let P : Ideal ℤ := Ideal.span {(p : ℤ)}
  let R := Localization.AtPrime P
  have hsub : IsLocalRing.residue R (algebraMap ℤ R m) = 1 ↔
      IsLocalRing.residue R (algebraMap ℤ R (m - 1)) = 0 := by
    rw [map_sub, map_one, map_sub, map_one, sub_eq_zero]
  rw [hsub, IsLocalRing.residue_eq_zero_iff,
    IsLocalization.AtPrime.to_map_mem_maximal_iff R P (m - 1), Ideal.mem_span_singleton]
/-- Canonical unit in $\mathbb{Z}_{(p)}^\times$ associated to an integer $m$ with $p \nmid m$. -/
noncomputable def intAtPrimeUnit (p : ℕ) [Fact (Nat.Prime p)] (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    (Localization.AtPrime (Ideal.span {(p : ℤ)}))ˣ :=
  ((IsLocalization.AtPrime.isUnit_to_map_iff (Localization.AtPrime (Ideal.span {(p : ℤ)}))
    (Ideal.span {(p : ℤ)}) m).mpr (fun h => hm (Ideal.mem_span_singleton.mp h))).unit
/-- Coercion of `intAtPrimeUnit` into $\mathbb{Z}_{(p)}$ equals $\iota_{\mathbb{Z}}(m)$. -/
theorem coe_intAtPrimeUnit (p : ℕ) [Fact (Nat.Prime p)] (m : ℤ) (hm : ¬ (p : ℤ) ∣ m) :
    ((intAtPrimeUnit p m hm : (Localization.AtPrime (Ideal.span {(p : ℤ)}))ˣ) :
      Localization.AtPrime (Ideal.span {(p : ℤ)})) =
      algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) m := IsUnit.unit_spec _
private lemma algebraMap_atPrime_int_rat (p : ℕ) [Fact (Nat.Prime p)] (m : ℤ) :
    algebraMap (Localization.AtPrime (Ideal.span {(p : ℤ)})) ℚ
      (algebraMap ℤ (Localization.AtPrime (Ideal.span {(p : ℤ)})) m) = (m : ℚ) :=
  IsLocalization.lift_eq _ m
private lemma units_map_intAtPrimeUnit_rat (p : ℕ) [Fact (Nat.Prime p)] (m : ℤ)
    (hm : ¬ (p : ℤ) ∣ m) (hm0 : (m : ℚ) ≠ 0) :
    Units.map (algebraMap (Localization.AtPrime (Ideal.span {(p : ℤ)})) ℚ :
        Localization.AtPrime (Ideal.span {(p : ℤ)}) →* ℚ)
      (intAtPrimeUnit p m hm) = Units.mk0 (m : ℚ) hm0 := by
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, Units.val_mk0]
  rw [coe_intAtPrimeUnit, algebraMap_atPrime_int_rat]
private lemma intAtPrimeUnit_ne_one (p : ℕ) [Fact (Nat.Prime p)] (m : ℤ) (hm : ¬ (p : ℤ) ∣ m)
    (hm0 : (m : ℚ) ≠ 0) (hm1 : (m : ℚ) ≠ 1) : intAtPrimeUnit p m hm ≠ 1 := by
  let R := Localization.AtPrime (Ideal.span {(p : ℤ)})
  intro h
  have hq := congrArg (fun u : Rˣ => ((Units.map (algebraMap R ℚ : R →* ℚ) u : ℚˣ) : ℚ)) h
  rw [units_map_intAtPrimeUnit_rat p m hm hm0, map_one] at hq
  exact hm1 hq
/-- An integer unit $m \in \mathbb{Z}_{(p)}^\times$ ($p \nmid m$) is a $1$-unit iff $p \mid m-1$. -/
theorem isCuspOneUnit_intAtPrimeUnit_iff (p : ℕ) [Fact (Nat.Prime p)] (m : ℤ)
    (hm : ¬ (p : ℤ) ∣ m) :
    IsCuspOneUnit (Localization.AtPrime (Ideal.span {(p : ℤ)})) (intAtPrimeUnit p m hm) ↔
      (p : ℤ) ∣ (m - 1) := by
  rw [isCuspOneUnit_iff_residue_eq_one, coe_intAtPrimeUnit]
  exact residue_algebraMap_int_eq_one_iff p m
/-- Concrete unit $6 = 1 + 5 \in \mathbb{Z}_{(5)}^\times$. -/
noncomputable def sixAtFiveUnit : (
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    Localization.AtPrime (Ideal.span {((5 : ℕ) : ℤ)}))ˣ :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intAtPrimeUnit 5 6 (by omega)
/-- Concrete Producer #1 for `IsCuspOneUnit`: $6 \in \mathbb{Z}_{(5)}^\times$ is a $1$-unit. -/
theorem isCuspOneUnit_sixAtFiveUnit :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    IsCuspOneUnit (Localization.AtPrime (Ideal.span {((5 : ℕ) : ℤ)})) sixAtFiveUnit := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (isCuspOneUnit_intAtPrimeUnit_iff 5 6 (by omega)).mpr (by omega)
/-- Non-degeneracy of `sixAtFiveUnit`: $6 \neq 1$ in $\mathbb{Z}_{(5)}^\times$. -/
theorem sixAtFiveUnit_ne_one : sixAtFiveUnit ≠ 1 :=
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  intAtPrimeUnit_ne_one 5 6 (by omega) (by norm_num) (by norm_num)
/-- Concrete unit $8 = 1 + 7 \in \mathbb{Z}_{(7)}^\times$. -/
noncomputable def eightAtSevenUnit : (
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    Localization.AtPrime (Ideal.span {((7 : ℕ) : ℤ)}))ˣ :=
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  intAtPrimeUnit 7 8 (by omega)
/-- Concrete Producer #2 for `IsCuspOneUnit`: $8 \in \mathbb{Z}_{(7)}^\times$ is a $1$-unit. -/
theorem isCuspOneUnit_eightAtSevenUnit :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    IsCuspOneUnit (Localization.AtPrime (Ideal.span {((7 : ℕ) : ℤ)})) eightAtSevenUnit := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact (isCuspOneUnit_intAtPrimeUnit_iff 7 8 (by omega)).mpr (by omega)
/-- Non-degeneracy of `eightAtSevenUnit`: $8 \neq 1$ in $\mathbb{Z}_{(7)}^\times$. -/
theorem eightAtSevenUnit_ne_one : eightAtSevenUnit ≠ 1 :=
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  intAtPrimeUnit_ne_one 7 8 (by omega) (by norm_num) (by norm_num)
/-- The rational unit $5 \in \mathbb{Q}^\times$. -/
def fiveRatUnit : ℚˣ := Units.mk0 5 (by norm_num)
/-- The rational unit $2 \in \mathbb{Q}^\times$. -/
def twoRatUnit : ℚˣ := Units.mk0 2 (by norm_num)
/-- The rational unit $7 \in \mathbb{Q}^\times$. -/
def sevenRatUnit : ℚˣ := Units.mk0 7 (by norm_num)
/-- The rational unit $3 \in \mathbb{Q}^\times$. -/
def threeRatUnit : ℚˣ := Units.mk0 3 (by norm_num)
/-- Exact vanishing criterion: $\bar{\partial}_{(p)}(\{p, m\}) = 0 \iff p \mid (m - 1)$. -/
theorem ratPrimeTameHom_prime_intUnit_eq_zero_iff (p : ℕ) (hp : Nat.Prime p) (m : ℤ)
    (hm : ¬ (p : ℤ) ∣ m) (hm0 : (m : ℚ) ≠ 0) :
    TauCeti.ratPrimeTameHom p hp (TauCeti.milnorSymbolTwo ℚ
      (Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero)) (Units.mk0 (m : ℚ) hm0)) = 0 ↔
      (p : ℤ) ∣ (m - 1) := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let R := Localization.AtPrime (Ideal.span {(p : ℤ)})
  have hπ_val : algebraMap R ℚ (algebraMap ℤ R (p : ℤ)) = (p : ℚ) := by simp
  have hπ : algebraMap R ℚ (algebraMap ℤ R (p : ℤ)) ≠ 0 :=
    hπ_val.symm ▸ Nat.cast_ne_zero.mpr hp.ne_zero
  have hp_unit : Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr hp.ne_zero) =
      Units.mk0 (algebraMap R ℚ (algebraMap ℤ R (p : ℤ))) hπ := Units.ext hπ_val.symm
  rw [hp_unit, (units_map_intAtPrimeUnit_rat p m hm hm0).symm,
    TauCeti.ratPrimeTameHom_milnorSymbolTwo]
  change Additive.ofMul (TauCeti.tameSymbol R ℚ (Units.mk0 (algebraMap R ℚ (algebraMap ℤ R _)) hπ)
    (Units.map (algebraMap R ℚ : R →* ℚ) (intAtPrimeUnit p m hm))) = 0 ↔ (p : ℤ) ∣ (m - 1)
  rw [TauCeti.tameSymbol_irreducible_unit R ℚ (int_prime_irreducible_atPrime p) hπ,
    ofMul_eq_zero, inv_eq_one]
  exact isCuspOneUnit_intAtPrimeUnit_iff p m hm
/-- Whenever $p \nmid m_1$ and $p \nmid m_2$, $\bar{\partial}_{(p)}(\{m_1, m_2\}) = 0$. -/
theorem ratPrimeTameHom_intUnit_pair_eq_zero (p : ℕ) (hp : Nat.Prime p) (m₁ m₂ : ℤ)
    (hm₁ : ¬ (p : ℤ) ∣ m₁) (hm₂ : ¬ (p : ℤ) ∣ m₂) (hm₁0 : (m₁ : ℚ) ≠ 0) (hm₂0 : (m₂ : ℚ) ≠ 0) :
    TauCeti.ratPrimeTameHom p hp
      (TauCeti.milnorSymbolTwo ℚ (Units.mk0 (m₁ : ℚ) hm₁0) (Units.mk0 (m₂ : ℚ) hm₂0)) = 0 := by
  let _ : Fact (Nat.Prime p) := ⟨hp⟩
  let R := Localization.AtPrime (Ideal.span {(p : ℤ)})
  rw [(units_map_intAtPrimeUnit_rat p m₁ hm₁ hm₁0).symm,
    (units_map_intAtPrimeUnit_rat p m₂ hm₂ hm₂0).symm, TauCeti.ratPrimeTameHom_def]
  exact milnorKTameHom_units_map R ℚ _ _
/-- The $5$-adic tame residue of $\{5, 2\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ is nonzero. -/
theorem ratPrimeTameHom_five_two_ne_zero :
    TauCeti.ratPrimeTameHom 5 (by decide)
      (TauCeti.milnorSymbolTwo ℚ fiveRatUnit twoRatUnit) ≠ 0 := by
  have heq : TauCeti.milnorSymbolTwo ℚ fiveRatUnit twoRatUnit =
      TauCeti.milnorSymbolTwo ℚ (Units.mk0 ((5 : ℕ) : ℚ) (by norm_num))
        (Units.mk0 ((2 : ℤ) : ℚ) (by norm_num)) := rfl
  rw [heq, ne_eq,
    ratPrimeTameHom_prime_intUnit_eq_zero_iff 5 (by decide) 2 (by omega) (by norm_num)]
  omega
/-- Concrete Producer #1A: $\{5, 2\} \neq 0$ in `TauCeti.MilnorKGroup ℚ 2`. -/
theorem milnorSymbolTwo_five_two_ne_zero : TauCeti.milnorSymbolTwo ℚ fiveRatUnit twoRatUnit ≠ 0 :=
  fun h => ratPrimeTameHom_five_two_ne_zero (by rw [h, map_zero])
/-- Non-$2$-torsion witness: $(2 : \mathbb{Z}) \cdot \{5, 2\} \neq 0$. -/
theorem two_zsmul_milnorSymbolTwo_five_two_ne_zero :
    (2 : ℤ) • TauCeti.milnorSymbolTwo ℚ fiveRatUnit twoRatUnit ≠ 0 := by
  intro h
  have himg := congrArg (TauCeti.ratPrimeTameHom 5 (by decide)) h
  rw [← milnorSymbolTwo_zpow_right, map_zero] at himg
  have hfour : TauCeti.milnorSymbolTwo ℚ fiveRatUnit (twoRatUnit ^ (2 : ℤ)) =
      TauCeti.milnorSymbolTwo ℚ (Units.mk0 ((5 : ℕ) : ℚ) (by norm_num))
        (Units.mk0 ((4 : ℤ) : ℚ) (by norm_num)) :=
    congrArg (TauCeti.milnorSymbolTwo ℚ fiveRatUnit) (Units.ext (by norm_num [twoRatUnit]))
  rw [hfour,
    ratPrimeTameHom_prime_intUnit_eq_zero_iff 5 (by decide) 4 (by omega) (by norm_num)] at himg
  omega
/-- The $7$-adic tame residue of $\{7, 3\} \in K_2^{\mathrm{M}}(\mathbb{Q})$ is nonzero. -/
theorem ratPrimeTameHom_seven_three_ne_zero :
    TauCeti.ratPrimeTameHom 7 (by decide)
      (TauCeti.milnorSymbolTwo ℚ sevenRatUnit threeRatUnit) ≠ 0 := by
  have heq : TauCeti.milnorSymbolTwo ℚ sevenRatUnit threeRatUnit =
      TauCeti.milnorSymbolTwo ℚ (Units.mk0 ((7 : ℕ) : ℚ) (by norm_num))
        (Units.mk0 ((3 : ℤ) : ℚ) (by norm_num)) := rfl
  rw [heq, ne_eq,
    ratPrimeTameHom_prime_intUnit_eq_zero_iff 7 (by decide) 3 (by omega) (by norm_num)]
  omega
/-- Concrete Producer #1B: $\{7, 3\} \neq 0$ in `TauCeti.MilnorKGroup ℚ 2`. -/
theorem milnorSymbolTwo_seven_three_ne_zero :
    TauCeti.milnorSymbolTwo ℚ sevenRatUnit threeRatUnit ≠ 0 :=
  fun h => ratPrimeTameHom_seven_three_ne_zero (by rw [h, map_zero])
/-- Orthogonality of prime tame homomorphisms: $\bar{\partial}_{(7)}(\{5, 2\}) = 0$. -/
theorem ratPrimeTameHom_seven_on_five_two_eq_zero :
    TauCeti.ratPrimeTameHom 7 (by decide) (TauCeti.milnorSymbolTwo ℚ fiveRatUnit twoRatUnit) = 0 :=
  ratPrimeTameHom_intUnit_pair_eq_zero 7 (by decide) 5 2 (by omega) (by omega)
    (by norm_num) (by norm_num)
/-- Orthogonality of prime tame homomorphisms: $\bar{\partial}_{(5)}(\{7, 3\}) = 0$. -/
theorem ratPrimeTameHom_five_on_seven_three_eq_zero : TauCeti.ratPrimeTameHom 5 (by decide)
    (TauCeti.milnorSymbolTwo ℚ sevenRatUnit threeRatUnit) = 0 :=
  ratPrimeTameHom_intUnit_pair_eq_zero 5 (by decide) 7 3 (by omega) (by omega)
    (by norm_num) (by norm_num)
/-- Distinctness of $\{5, 2\}$ and $\{7, 3\}$ in `TauCeti.MilnorKGroup ℚ 2`. -/
theorem milnorSymbolTwo_five_two_ne_seven_three :
    TauCeti.milnorSymbolTwo ℚ fiveRatUnit twoRatUnit ≠
      TauCeti.milnorSymbolTwo ℚ sevenRatUnit threeRatUnit := fun h =>
  ratPrimeTameHom_five_two_ne_zero
    ((congrArg (TauCeti.ratPrimeTameHom 5 (by decide)) h).trans
      ratPrimeTameHom_five_on_seven_three_eq_zero)
end RatMilnorProducers

/-! ### 5. Rank-$24$ Tensor Siegel-Symbol Tower -/

section SiegelUnitCarrier
/-- Free $R$-module $\mathcal{U}_R(G)$ of finitely supported $R$-linear combinations on $G$. -/
structure SiegelUnitModule (R G : Type*) [Semiring R] where
  /-- Constructor from $G \to_0 R$. -/
  ofFinsupp ::
  /-- Underlying coordinate function $G \to_0 R$. -/
  toFinsupp : G →₀ R
/-- Extensionality for `SiegelUnitModule`. -/
theorem SiegelUnitModule.ext {R G : Type*} [Semiring R] {x y : SiegelUnitModule R G}
    (h : x.toFinsupp = y.toFinsupp) : x = y := congrArg SiegelUnitModule.ofFinsupp h
/-- Additive commutative group structure on `SiegelUnitModule R G`. -/
noncomputable scoped instance instAddCommGroupSiegelUnitModule {R G : Type*} [Ring R] :
    AddCommGroup (SiegelUnitModule R G) where
  zero := ⟨0⟩
  add x y := ⟨x.toFinsupp + y.toFinsupp⟩
  neg x := ⟨-x.toFinsupp⟩
  sub x y := ⟨x.toFinsupp - y.toFinsupp⟩
  nsmul n x := ⟨n • x.toFinsupp⟩
  zsmul n x := ⟨n • x.toFinsupp⟩
  add_assoc _ _ _ := SiegelUnitModule.ext (add_assoc _ _ _)
  zero_add _ := SiegelUnitModule.ext (zero_add _)
  add_zero _ := SiegelUnitModule.ext (add_zero _)
  nsmul_zero _ := SiegelUnitModule.ext (zero_smul ℕ _)
  nsmul_succ n _ := SiegelUnitModule.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := SiegelUnitModule.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := SiegelUnitModule.ext (zero_smul ℤ _)
  zsmul_succ' n _ := SiegelUnitModule.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := SiegelUnitModule.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := SiegelUnitModule.ext (neg_add_cancel _)
  add_comm _ _ := SiegelUnitModule.ext (add_comm _ _)
/-- Left $R$-module structure on `SiegelUnitModule R G`. -/
noncomputable scoped instance instModuleSiegelUnitModule {R G : Type*} [Ring R] :
    Module R (SiegelUnitModule R G) where
  smul r x := ⟨r • x.toFinsupp⟩
  one_smul _ := SiegelUnitModule.ext (one_smul R _)
  mul_smul r s _ := SiegelUnitModule.ext (mul_smul r s _)
  smul_zero r := SiegelUnitModule.ext (smul_zero r)
  smul_add r _ _ := SiegelUnitModule.ext (smul_add r _ _)
  add_smul r s _ := SiegelUnitModule.ext (add_smul r s _)
  zero_smul _ := SiegelUnitModule.ext (zero_smul R _)
/-- Left-translation `DistribMulAction` of a monoid $G$ on `SiegelUnitModule R G`. -/
noncomputable scoped instance instDistribMulActionSiegelUnitModule {R G : Type*} [Ring R]
    [Monoid G] : DistribMulAction G (SiegelUnitModule R G) where
  smul g x := ⟨Finsupp.lmapDomain R R (g * ·) x.toFinsupp⟩
  one_smul x := by
    apply SiegelUnitModule.ext
    have hid : ((1 : G) * ·) = id := funext one_mul
    change Finsupp.mapDomain ((1 : G) * ·) x.toFinsupp = x.toFinsupp
    rw [hid, Finsupp.mapDomain_id]
  mul_smul g₁ g₂ x := by
    apply SiegelUnitModule.ext
    change Finsupp.mapDomain ((g₁ * g₂) * ·) x.toFinsupp =
      Finsupp.mapDomain (g₁ * ·) (Finsupp.mapDomain (g₂ * ·) x.toFinsupp)
    have hmul : ((g₁ * g₂) * ·) = (g₁ * ·) ∘ (g₂ * ·) := funext fun h => mul_assoc g₁ g₂ h
    rw [hmul, Finsupp.mapDomain_comp]
  smul_zero g := SiegelUnitModule.ext (map_zero (Finsupp.lmapDomain R R (g * ·)))
  smul_add g _ _ := SiegelUnitModule.ext (map_add (Finsupp.lmapDomain R R (g * ·)) _ _)
/-- Commutativity of the diamond $G$-action with $R$-scalars on `SiegelUnitModule R G`. -/
scoped instance instSMulCommClassSiegelUnitModule {R G : Type*} [Ring R] [Monoid G] :
    SMulCommClass G R (SiegelUnitModule R G) where
  smul_comm g r x := SiegelUnitModule.ext (map_smul (Finsupp.lmapDomain R R (g * ·)) r x.toFinsupp)
/-- Canonical generator $r \cdot \delta_g \in \mathcal{U}_R(G)$. -/
noncomputable def siegelUnitSingle (R : Type*) {G : Type*} [Ring R] (g : G) (r : R) :
    SiegelUnitModule R G := ⟨Finsupp.single g r⟩
/-- Canonical $R$-linear equivalence $\mathcal{U}_R(G) \simeq_R (G \to_0 R)$. -/
noncomputable def siegelUnitLinearEquiv (R G : Type*) [Ring R] :
    SiegelUnitModule R G ≃ₗ[R] (G →₀ R) where
  toFun := SiegelUnitModule.toFinsupp
  invFun := SiegelUnitModule.ofFinsupp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
private lemma smul_siegelUnitSingle {R G : Type*} [Ring R] [Monoid G] (g h : G) (r : R) :
    g • siegelUnitSingle R h r = siegelUnitSingle R (g * h) r :=
  SiegelUnitModule.ext Finsupp.mapDomain_single
end SiegelUnitCarrier

/-- Universal tensor symbol module $\mathcal{T}_R(M_1, M_2)$ wrapping $M_1 \otimes_R M_2$. -/
structure TensorSymbolModule (R M₁ M₂ : Type*) [CommRing R]
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂] where
  /-- Constructor from $M_1 \otimes_R M_2$. -/
  ofTensor ::
  /-- Underlying tensor in $M_1 \otimes_R M_2$. -/
  toTensor : M₁ ⊗[R] M₂

section TensorSymbolInstances
variable {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]
/-- Extensionality for `TensorSymbolModule`. -/
theorem TensorSymbolModule.ext {x y : TensorSymbolModule R M₁ M₂} (h : x.toTensor = y.toTensor) :
    x = y := congrArg TensorSymbolModule.ofTensor h
/-- Additive commutative group structure on `TensorSymbolModule R M₁ M₂`. -/
scoped instance instAddCommGroupTensorSymbolModule :
    AddCommGroup (TensorSymbolModule R M₁ M₂) where
  zero := ⟨0⟩
  add x y := ⟨x.toTensor + y.toTensor⟩
  neg x := ⟨-x.toTensor⟩
  sub x y := ⟨x.toTensor - y.toTensor⟩
  nsmul n x := ⟨n • x.toTensor⟩
  zsmul n x := ⟨n • x.toTensor⟩
  add_assoc _ _ _ := TensorSymbolModule.ext (add_assoc _ _ _)
  zero_add _ := TensorSymbolModule.ext (zero_add _)
  add_zero _ := TensorSymbolModule.ext (add_zero _)
  nsmul_zero _ := TensorSymbolModule.ext (zero_smul ℕ _)
  nsmul_succ n _ := TensorSymbolModule.ext (succ_nsmul _ n)
  sub_eq_add_neg _ _ := TensorSymbolModule.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := TensorSymbolModule.ext (zero_smul ℤ _)
  zsmul_succ' n _ := TensorSymbolModule.ext (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := TensorSymbolModule.ext (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := TensorSymbolModule.ext (neg_add_cancel _)
  add_comm _ _ := TensorSymbolModule.ext (add_comm _ _)
/-- $R$-module structure on `TensorSymbolModule R M₁ M₂`. -/
scoped instance instModuleTensorSymbolModule : Module R (TensorSymbolModule R M₁ M₂) where
  smul r x := ⟨r • x.toTensor⟩
  one_smul _ := TensorSymbolModule.ext (one_smul R _)
  mul_smul r s _ := TensorSymbolModule.ext (mul_smul r s _)
  smul_zero r := TensorSymbolModule.ext (smul_zero r)
  smul_add r _ _ := TensorSymbolModule.ext (smul_add r _ _)
  add_smul r s _ := TensorSymbolModule.ext (add_smul r s _)
  zero_smul _ := TensorSymbolModule.ext (zero_smul R _)
end TensorSymbolInstances

section TensorSymbolActions
variable {R G₁ G₂ M₁ M₂ : Type*} [CommRing R] [Monoid G₁] [Monoid G₂]
  [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁] [SMulCommClass G₁ R M₁]
  [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂] [SMulCommClass G₂ R M₂]
/-- Factorwise $(G_1 \times G_2)$-action on `TensorSymbolModule R M₁ M₂`. -/
noncomputable scoped instance instDistribMulActionTensorSymbolModule :
    DistribMulAction (G₁ × G₂) (TensorSymbolModule R M₁ M₂) where
  smul p z := ⟨TensorProduct.map (groupElemLin R M₁ p.1) (groupElemLin R M₂ p.2) z.toTensor⟩
  one_smul z := by
    apply TensorSymbolModule.ext
    have h1 : groupElemLin R M₁ (1 : G₁) = LinearMap.id := LinearMap.ext (one_smul G₁)
    have h2 : groupElemLin R M₂ (1 : G₂) = LinearMap.id := LinearMap.ext (one_smul G₂)
    change TensorProduct.map (groupElemLin R M₁ (1 : G₁)) (groupElemLin R M₂ (1 : G₂))
      z.toTensor = z.toTensor
    rw [h1, h2, TensorProduct.map_id, LinearMap.id_apply]
  mul_smul p q z := by
    apply TensorSymbolModule.ext
    have h1 : groupElemLin R M₁ (p.1 * q.1) =
        (groupElemLin R M₁ p.1).comp (groupElemLin R M₁ q.1) := LinearMap.ext (mul_smul p.1 q.1)
    have h2 : groupElemLin R M₂ (p.2 * q.2) =
        (groupElemLin R M₂ p.2).comp (groupElemLin R M₂ q.2) := LinearMap.ext (mul_smul p.2 q.2)
    change TensorProduct.map (groupElemLin R M₁ (p.1 * q.1)) (groupElemLin R M₂ (p.2 * q.2))
      z.toTensor = _
    rw [h1, h2, TensorProduct.map_comp, LinearMap.comp_apply]
    rfl
  smul_zero _ := TensorSymbolModule.ext (map_zero _)
  smul_add _ _ _ := TensorSymbolModule.ext (map_add _ _ _)
/-- Commutativity of the $(G_1 \times G_2)$-action with $R$-scalars on `TensorSymbolModule`. -/
scoped instance instSMulCommClassTensorSymbolModule :
    SMulCommClass (G₁ × G₂) R (TensorSymbolModule R M₁ M₂) where
  smul_comm p r z := TensorSymbolModule.ext
    (map_smul (TensorProduct.map (groupElemLin R M₁ p.1) (groupElemLin R M₂ p.2)) r z.toTensor)
end TensorSymbolActions

section TensorSymbolMaps
variable (R M₁ M₂ : Type*) [CommRing R] [AddCommGroup M₁] [Module R M₁]
  [AddCommGroup M₂] [Module R M₂]
/-- Canonical $R$-linear equivalence $\mathcal{T}_R(M_1, M_2) \simeq_R (M_1 \otimes_R M_2)$. -/
def tensorSymbolLinearEquiv : TensorSymbolModule R M₁ M₂ ≃ₗ[R] (M₁ ⊗[R] M₂) where
  toFun := TensorSymbolModule.toTensor
  invFun := TensorSymbolModule.ofTensor
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
/-- Universal $R$-bilinear symbol map $M_1 \to_R M_2 \to_R \mathcal{T}_R(M_1, M_2)$. -/
def tensorSymbolBilin : M₁ →ₗ[R] M₂ →ₗ[R] TensorSymbolModule R M₁ M₂ :=
  LinearMap.mk₂ R (fun x y => ⟨x ⊗ₜ[R] y⟩)
    (fun x₁ x₂ y => TensorSymbolModule.ext (TensorProduct.add_tmul x₁ x₂ y))
    (fun r x y => TensorSymbolModule.ext (TensorProduct.smul_tmul' r x y))
    (fun x y₁ y₂ => TensorSymbolModule.ext (TensorProduct.tmul_add x y₁ y₂))
    (fun r x y => TensorSymbolModule.ext (TensorProduct.tmul_smul r x y))
/-- Evaluation of `tensorSymbolBilin`: $(x, y) \mapsto \mathrm{ofTensor}(x \otimes y)$. -/
theorem tensorSymbolBilin_apply (x : M₁) (y : M₂) :
    tensorSymbolBilin R M₁ M₂ x y = ⟨x ⊗ₜ[R] y⟩ := rfl
end TensorSymbolMaps

section SiegelTensorProducer
/-- The universal tensor pairing `tensorSymbolBilin` is $(G_1 \times G_2)$-equivariant. -/
theorem isDiamondEquivariantSymbol_tensorSymbolBilin (G₁ G₂ : Type*) {R M₁ M₂ : Type*} [CommRing R]
    [Group G₁] [Group G₂] [AddCommGroup M₁] [Module R M₁] [DistribMulAction G₁ M₁]
    [SMulCommClass G₁ R M₁] [AddCommGroup M₂] [Module R M₂] [DistribMulAction G₂ M₂]
    [SMulCommClass G₂ R M₂] : IsDiamondEquivariantSymbol G₁ G₂ (tensorSymbolBilin R M₁ M₂) :=
  fun _ _ x y => TensorSymbolModule.ext (TensorProduct.map_tmul _ _ x y)
/-- Rank-$24$ Siegel-symbol module for `(ZMod 5)ˣ × (ZMod 7)ˣ`. -/
abbrev ModFiveSevenSymbolModule (R : Type*) [CommRing R] : Type _ :=
  TensorSymbolModule R (SiegelUnitModule R (ZMod 5)ˣ) (SiegelUnitModule R (ZMod 7)ˣ)
/-- Rank-$8$ companion Siegel-symbol module for `(ZMod 3)ˣ × (ZMod 5)ˣ`. -/
abbrev ModThreeFiveSymbolModule (R : Type*) [CommRing R] : Type _ :=
  TensorSymbolModule R (SiegelUnitModule R (ZMod 3)ˣ) (SiegelUnitModule R (ZMod 5)ˣ)
/-- Concrete Producer #1 for `IsDiamondEquivariantSymbol` on `ModFiveSevenSymbolModule ℤ`. -/
theorem isDiamondEquivariantSymbol_modFiveSeven :
    IsDiamondEquivariantSymbol (ZMod 5)ˣ (ZMod 7)ˣ
      (tensorSymbolBilin ℤ (SiegelUnitModule ℤ (ZMod 5)ˣ) (SiegelUnitModule ℤ (ZMod 7)ˣ)) :=
  isDiamondEquivariantSymbol_tensorSymbolBilin (ZMod 5)ˣ (ZMod 7)ˣ
/-- Concrete Producer #2 for `IsDiamondEquivariantSymbol` on `ModThreeFiveSymbolModule ℤ`. -/
theorem isDiamondEquivariantSymbol_modThreeFive :
    IsDiamondEquivariantSymbol (ZMod 3)ˣ (ZMod 5)ˣ
      (tensorSymbolBilin ℤ (SiegelUnitModule ℤ (ZMod 3)ˣ) (SiegelUnitModule ℤ (ZMod 5)ˣ)) :=
  isDiamondEquivariantSymbol_tensorSymbolBilin (ZMod 3)ˣ (ZMod 5)ˣ
/-- Explicit $R$-basis of `ModFiveSevenSymbolModule R` of size $24$. -/
noncomputable def modFiveSevenBasis (R : Type*) [CommRing R] :
    Module.Basis ((ZMod 5)ˣ × (ZMod 7)ˣ) R (ModFiveSevenSymbolModule R) :=
  let b₅ := (Finsupp.basisSingleOne (R := R) (ι := (ZMod 5)ˣ)).map
    (siegelUnitLinearEquiv R (ZMod 5)ˣ).symm
  let b₇ := (Finsupp.basisSingleOne (R := R) (ι := (ZMod 7)ˣ)).map
    (siegelUnitLinearEquiv R (ZMod 7)ˣ).symm
  (b₅.tensorProduct b₇).map
    (tensorSymbolLinearEquiv R (SiegelUnitModule R (ZMod 5)ˣ) (SiegelUnitModule R (ZMod 7)ˣ)).symm
/-- Coordinate equivalence `ModFiveSevenSymbolModule R ≃ₗ[R] (((ZMod 5)ˣ × (ZMod 7)ˣ) →₀ R)`. -/
noncomputable def modFiveSevenBasisEquiv (R : Type*) [CommRing R] :
    ModFiveSevenSymbolModule R ≃ₗ[R] (((ZMod 5)ˣ × (ZMod 7)ˣ) →₀ R) := (modFiveSevenBasis R).repr
/-- The basis index set `(ZMod 5)ˣ × (ZMod 7)ˣ` has cardinality $24$. -/
theorem card_modFiveSeven_index_eq_twenty_four :
    Fintype.card ((ZMod 5)ˣ × (ZMod 7)ˣ) = 24 ∧ Nat.card ((ZMod 5)ˣ × (ZMod 7)ˣ) = 24 := by
  have hfin : Fintype.card ((ZMod 5)ˣ × (ZMod 7)ˣ) = 24 := by decide
  exact ⟨hfin, Nat.card_eq_fintype_card.trans hfin⟩
/-- Base $(2, 3)$-smoothed Siegel class in `ModFiveSevenSymbolModule R` for $(4, 9)$. -/
noncomputable def modFiveSevenSmoothedBase (R : Type*) [CommRing R] : ModFiveSevenSymbolModule R :=
  smoothedSiegelPair
    (tensorSymbolBilin R (SiegelUnitModule R (ZMod 5)ˣ) (SiegelUnitModule R (ZMod 7)ˣ))
    (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) (4 : R)
    (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ) (9 : R)
    (siegelUnitSingle R (1 : (ZMod 5)ˣ) 1) (siegelUnitSingle R (1 : (ZMod 7)ˣ) 1)
private lemma modFiveSevenBasisEquiv_pure (R : Type*) [CommRing R]
    (g₁ : (ZMod 5)ˣ) (g₂ : (ZMod 7)ˣ) :
    modFiveSevenBasisEquiv R
      (tensorSymbolBilin R (SiegelUnitModule R (ZMod 5)ˣ) (SiegelUnitModule R (ZMod 7)ˣ)
        (siegelUnitSingle R g₁ 1) (siegelUnitSingle R g₂ 1)) = Finsupp.single (g₁, g₂) 1 := by
  have hb : tensorSymbolBilin R (SiegelUnitModule R (ZMod 5)ˣ) (SiegelUnitModule R (ZMod 7)ˣ)
      (siegelUnitSingle R g₁ 1) (siegelUnitSingle R g₂ 1) = modFiveSevenBasis R (g₁, g₂) := by
    simp [modFiveSevenBasis, Module.Basis.tensorProduct_apply, siegelUnitSingle,
      siegelUnitLinearEquiv, tensorSymbolLinearEquiv, tensorSymbolBilin_apply]
  rw [hb, modFiveSevenBasisEquiv, Module.Basis.repr_self]
private lemma modFiveSeven_shifted_coord (g₁ : (ZMod 5)ˣ) (g₂ : (ZMod 7)ˣ) :
    modFiveSevenBasisEquiv ℚ ((g₁, g₂) • modFiveSevenSmoothedBase ℚ) (1, 1) =
      36 * Finsupp.single (g₁, g₂) (1 : ℚ) (1, 1) -
        4 * Finsupp.single (g₁, g₂ * (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)) (1 : ℚ) (1, 1) -
        9 * Finsupp.single (g₁ * (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ), g₂) (1 : ℚ) (1, 1) +
        Finsupp.single (g₁ * (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ),
          g₂ * (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)) (1 : ℚ) (1, 1) := by
  let c₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let d₃ : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
  let B := tensorSymbolBilin ℚ (SiegelUnitModule ℚ (ZMod 5)ˣ) (SiegelUnitModule ℚ (ZMod 7)ˣ)
  have hsh : (g₁, g₂) • modFiveSevenSmoothedBase ℚ =
      (36 : ℚ) • B (siegelUnitSingle ℚ g₁ 1) (siegelUnitSingle ℚ g₂ 1) -
        (4 : ℚ) • B (siegelUnitSingle ℚ g₁ 1) (siegelUnitSingle ℚ (g₂ * d₃) 1) -
        (9 : ℚ) • B (siegelUnitSingle ℚ (g₁ * c₂) 1) (siegelUnitSingle ℚ g₂ 1) +
        B (siegelUnitSingle ℚ (g₁ * c₂) 1) (siegelUnitSingle ℚ (g₂ * d₃) 1) := by
    rw [modFiveSevenSmoothedBase, smoothedSiegelPair_def,
      isDiamondEquivariantSymbol_tensorSymbolBilin (ZMod 5)ˣ (ZMod 7)ˣ g₁ g₂,
      smul_sub, smul_sub, smul_comm g₁ (4 : ℚ), smul_comm g₂ (9 : ℚ)]
    simp only [smul_siegelUnitSingle, mul_one]
    change B ((4 : ℚ) • siegelUnitSingle ℚ g₁ 1 - siegelUnitSingle ℚ (g₁ * c₂) 1)
      ((9 : ℚ) • siegelUnitSingle ℚ g₂ 1 - siegelUnitSingle ℚ (g₂ * d₃) 1) = _
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub, smul_smul]
    norm_num
    abel
  rw [hsh, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, modFiveSevenBasisEquiv_pure,
    modFiveSevenBasisEquiv_pure, modFiveSevenBasisEquiv_pure, modFiveSevenBasisEquiv_pure]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  rfl
private lemma modFiveSevenSmoothedBase_coord_one_one :
    modFiveSevenBasisEquiv ℚ (modFiveSevenSmoothedBase ℚ) (1, 1) = 36 := by
  have h1 := modFiveSeven_shifted_coord 1 1
  have h11 : ((1 : (ZMod 5)ˣ), (1 : (ZMod 7)ˣ)) • modFiveSevenSmoothedBase ℚ =
      modFiveSevenSmoothedBase ℚ := one_smul ((ZMod 5)ˣ × (ZMod 7)ˣ) _
  rw [h11, one_mul, one_mul] at h1
  have hne1 : ((1 : (ZMod 5)ˣ), (1 : (ZMod 7)ˣ)) ≠
      (1, (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)) := by decide
  have hne2 : ((1 : (ZMod 5)ˣ), (1 : (ZMod 7)ˣ)) ≠
      ((⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ), 1) := by decide
  have hne3 : ((1 : (ZMod 5)ˣ), (1 : (ZMod 7)ˣ)) ≠
      ((⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ),
       (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ)) := by decide
  rw [h1, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne1,
    Finsupp.single_eq_of_ne hne2, Finsupp.single_eq_of_ne hne3]
  norm_num
/-- Non-vanishing of `modFiveSevenSmoothedBase ℚ` in `ModFiveSevenSymbolModule ℚ`. -/
theorem modFiveSevenSmoothedBase_ne_zero : modFiveSevenSmoothedBase ℚ ≠ 0 := by
  intro h0
  have hcoord := congrArg (fun w => modFiveSevenBasisEquiv ℚ w (1, 1)) h0
  rw [modFiveSevenSmoothedBase_coord_one_one, map_zero, Finsupp.zero_apply] at hcoord
  norm_num at hcoord
/-- Concrete $(c, d) \leftrightarrow (c', d')$ cancellation on `ModFiveSevenSymbolModule R`. -/
theorem modFiveSeven_beilinson_siegel_cancellation (R : Type*) [CommRing R] (c c' : (ZMod 5)ˣ)
    (α_c α_c' : R) (d d' : (ZMod 7)ˣ) (β_d β_d' : R) (x : SiegelUnitModule R (ZMod 5)ˣ)
    (y : SiegelUnitModule R (ZMod 7)ˣ) :
    leftDiamondSmoothingOp R (ZMod 7)ˣ (ModFiveSevenSymbolModule R) α_c' c'
      (rightDiamondSmoothingOp R (ZMod 5)ˣ (ModFiveSevenSymbolModule R) β_d' d'
        (smoothedSiegelPair (tensorSymbolBilin R _ _) c α_c d β_d x y)) =
    leftDiamondSmoothingOp R (ZMod 7)ˣ (ModFiveSevenSymbolModule R) α_c c
      (rightDiamondSmoothingOp R (ZMod 5)ˣ (ModFiveSevenSymbolModule R) β_d d
        (smoothedSiegelPair (tensorSymbolBilin R _ _) c' α_c' d' β_d' x y)) :=
  smoothedSiegelPair_comm_cancellation
    (isDiamondEquivariantSymbol_tensorSymbolBilin (ZMod 5)ˣ (ZMod 7)ˣ)
    c c' α_c α_c' d d' β_d β_d' x y
/-- Nontrivial diamond Frobenius norm step $N_n(w) = (2, 3) \cdot w$. -/
noncomputable def modFiveSevenNormStep (_n : ℕ) :
    ModFiveSevenSymbolModule ℚ →ₗ[ℚ] ModFiveSevenSymbolModule ℚ :=
  groupElemLin ℚ (ModFiveSevenSymbolModule ℚ)
    ((⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ), (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ))
/-- Levelwise $U_p$-operator $U_{p, n}(w) = 3 w$ on `ModFiveSevenSymbolModule ℚ`. -/
noncomputable def modFiveSevenUpOp (_n : ℕ) :
    ModFiveSevenSymbolModule ℚ →ₗ[ℚ] ModFiveSevenSymbolModule ℚ := (3 : ℚ) • LinearMap.id
/-- Concrete rank-$24$ $U_p$-tower sequence $z_{5, 7}^{(n)} = 3^n ((2^{-n}, 3^{-n}) \cdot z_0)$. -/
noncomputable def modFiveSevenTowerSeq (n : ℕ) : ModFiveSevenSymbolModule ℚ :=
  ((3 : ℚ) ^ n) • ((((⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ),
    (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ))⁻¹ ^ n) • modFiveSevenSmoothedBase ℚ)
/-- Concrete rank-$24$ Kato zeta tower sequence matching `modFiveSevenTowerSeq` for $n \ge 1$. -/
noncomputable def modFiveSevenKatoTowerSeq : ℕ → ModFiveSevenSymbolModule ℚ
  | 0 => modFiveSevenSmoothedBase ℚ
  | n + 1 => modFiveSevenTowerSeq (n + 1)
/-- Concrete Producer #1 for `IsUpTowerSequence` on `ModFiveSevenSymbolModule ℚ`. -/
theorem isUpTowerSequence_modFiveSevenTowerSeq :
    IsUpTowerSequence modFiveSevenNormStep modFiveSevenUpOp modFiveSevenTowerSeq := by
  intro n
  let γ : (ZMod 5)ˣ × (ZMod 7)ˣ := (⟨2, 3, by decide, by decide⟩, ⟨3, 5, by decide, by decide⟩)
  change γ • (((3 : ℚ) ^ (n + 1)) • ((γ⁻¹ ^ (n + 1)) • modFiveSevenSmoothedBase ℚ)) =
    (3 : ℚ) • (((3 : ℚ) ^ n) • ((γ⁻¹ ^ n) • modFiveSevenSmoothedBase ℚ))
  rw [smul_comm γ ((3 : ℚ) ^ (n + 1)), ← mul_smul]
  have hgrp : γ * (γ⁻¹ ^ (n + 1)) = γ⁻¹ ^ n := by
    rw [pow_succ', ← mul_assoc, mul_inv_cancel, one_mul]
  rw [hgrp, pow_succ', smul_smul]
/-- Concrete Producer #1 for `IsKatoZetaTowerSequence` on `ModFiveSevenSymbolModule ℚ`. -/
theorem isKatoZetaTowerSequence_modFiveSevenKatoTowerSeq :
    IsKatoZetaTowerSequence modFiveSevenNormStep
      0 LinearMap.id 2 modFiveSevenUpOp modFiveSevenKatoTowerSeq := by
  refine ⟨?_, fun n => isUpTowerSequence_modFiveSevenTowerSeq (n + 1)⟩
  have hbase := isUpTowerSequence_modFiveSevenTowerSeq 0
  change modFiveSevenNormStep 0 (modFiveSevenTowerSeq 1) =
    unramifiedEulerOperator 0 LinearMap.id 2 (modFiveSevenSmoothedBase ℚ)
  rw [hbase]
  change (3 : ℚ) • (((3 : ℚ) ^ 0) • ((((⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ),
    (⟨3, 5, by decide, by decide⟩ : (ZMod 7)ˣ))⁻¹ ^ 0) • modFiveSevenSmoothedBase ℚ)) =
    modFiveSevenSmoothedBase ℚ - 0 + ((2 : ℕ) : ℚ) • modFiveSevenSmoothedBase ℚ
  rw [pow_zero, one_smul, pow_zero, one_smul, sub_zero]
  have h3 : (3 : ℚ) = 1 + ((2 : ℕ) : ℚ) := by norm_num
  rw [h3, add_smul, one_smul]

/-- Concrete rank-$8$ $U_p$-tower sequence on `ModThreeFiveSymbolModule ℚ` with $\alpha_p = 5$. -/
noncomputable def modThreeFiveTowerSeq (n : ℕ) : ModThreeFiveSymbolModule ℚ :=
  ((5 : ℚ) ^ n) • tensorSymbolBilin ℚ _ _
    (siegelUnitSingle ℚ (1 : (ZMod 3)ˣ) 1) (siegelUnitSingle ℚ (1 : (ZMod 5)ˣ) 1)
/-- Concrete rank-$8$ Kato zeta tower sequence on `ModThreeFiveSymbolModule ℚ`. -/
noncomputable def modThreeFiveKatoTowerSeq : ℕ → ModThreeFiveSymbolModule ℚ
  | 0 => modThreeFiveTowerSeq 0
  | n + 1 => modThreeFiveTowerSeq (n + 1)
/-- Concrete Producer #2 for `IsUpTowerSequence` on `ModThreeFiveSymbolModule ℚ`. -/
theorem isUpTowerSequence_modThreeFiveTowerSeq :
    IsUpTowerSequence
      (fun _ => (LinearMap.id : ModThreeFiveSymbolModule ℚ →ₗ[ℚ] ModThreeFiveSymbolModule ℚ))
      (fun _ => (5 : ℚ) • LinearMap.id) modThreeFiveTowerSeq := fun n => by
  simp only [modThreeFiveTowerSeq, LinearMap.id_apply, LinearMap.smul_apply, pow_succ', smul_smul]
/-- Concrete Producer #2 for `IsKatoZetaTowerSequence` on `ModThreeFiveSymbolModule ℚ`. -/
theorem isKatoZetaTowerSequence_modThreeFiveKatoTowerSeq :
    IsKatoZetaTowerSequence
      (fun _ => (LinearMap.id : ModThreeFiveSymbolModule ℚ →ₗ[ℚ] ModThreeFiveSymbolModule ℚ))
      0 ((2 : ℚ) • LinearMap.id) 2 (fun _ => (5 : ℚ) • LinearMap.id) modThreeFiveKatoTowerSeq := by
  refine ⟨?_, fun n => isUpTowerSequence_modThreeFiveTowerSeq (n + 1)⟩
  change modThreeFiveTowerSeq 1 =
    unramifiedEulerOperator 0 ((2 : ℚ) • LinearMap.id) 2 (modThreeFiveTowerSeq 0)
  simp only [modThreeFiveTowerSeq, unramifiedEulerOperator_def, LinearMap.add_apply,
    sub_zero, LinearMap.id_apply, LinearMap.smul_apply, pow_zero, one_smul, smul_smul]
  have h5 : (5 : ℚ) ^ (0 + 1) = 1 + ((2 : ℕ) : ℚ) * 2 := by norm_num
  rw [h5, add_smul, one_smul]

/-- Ordinary $3^{-n}$-stabilization of `modFiveSevenTowerSeq` is norm-compatible. -/
theorem modFiveSeven_stabilized_mem_normCompatibleSubmodule :
    ordinaryStabilizedSeq (Units.mk0 (3 : ℚ) (by norm_num)) modFiveSevenTowerSeq ∈
      normCompatibleSubmodule ℚ (fun _ => ModFiveSevenSymbolModule ℚ) modFiveSevenNormStep :=
  ordinaryStabilizedSeq_mem_normCompatibleSubmodule
    isUpTowerSequence_modFiveSevenTowerSeq (Units.mk0 (3 : ℚ) (by norm_num)) (fun _ => rfl)
/-- Level-$0$ non-vanishing of the stabilized rank-$24$ Siegel tower sequence. -/
theorem modFiveSeven_stabilized_zero_ne_zero :
    ordinaryStabilizedSeq (Units.mk0 (3 : ℚ) (by norm_num)) modFiveSevenTowerSeq 0 ≠ 0 := by
  rw [ordinaryStabilizedSeq_zero, modFiveSevenTowerSeq, pow_zero, one_smul, pow_zero, one_smul]
  exact modFiveSevenSmoothedBase_ne_zero
/-- Level-$1$ non-constancy: $\widetilde{z}_{5, 7}^{(1)} \neq \widetilde{z}_{5, 7}^{(0)}$. -/
theorem modFiveSeven_stabilized_one_ne_zero_level :
    ordinaryStabilizedSeq (Units.mk0 (3 : ℚ) (by norm_num)) modFiveSevenTowerSeq 1 ≠
      ordinaryStabilizedSeq (Units.mk0 (3 : ℚ) (by norm_num)) modFiveSevenTowerSeq 0 := by
  intro heq
  let c₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let d₃ : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
  let γ : (ZMod 5)ˣ × (ZMod 7)ˣ := (c₂, d₃)
  have h0 : ordinaryStabilizedSeq (Units.mk0 (3 : ℚ) (by norm_num)) modFiveSevenTowerSeq 0 =
      modFiveSevenSmoothedBase ℚ := by
    rw [ordinaryStabilizedSeq_zero, modFiveSevenTowerSeq, pow_zero, one_smul, pow_zero, one_smul]
  have h3inv : (((Units.mk0 (3 : ℚ) (by norm_num))⁻¹ : ℚˣ) : ℚ) * 3 = 1 := by norm_num
  have h1 : ordinaryStabilizedSeq (Units.mk0 (3 : ℚ) (by norm_num)) modFiveSevenTowerSeq 1 =
      γ⁻¹ • modFiveSevenSmoothedBase ℚ := by
    rw [ordinaryStabilizedSeq_apply, modFiveSevenTowerSeq, pow_one, pow_one, pow_one,
      smul_smul, h3inv, one_smul]
  rw [h0, h1] at heq
  have hact := congrArg (fun w => γ • w) heq
  rw [smul_inv_smul] at hact
  have hcoord := congrArg (fun w => modFiveSevenBasisEquiv ℚ w (1, 1)) hact
  have hs1 : ((1 : (ZMod 5)ˣ), (1 : (ZMod 7)ˣ)) ≠ (c₂, d₃) := by decide
  have hs2 : ((1 : (ZMod 5)ˣ), (1 : (ZMod 7)ˣ)) ≠ (c₂, d₃ * d₃) := by decide
  have hs3 : ((1 : (ZMod 5)ˣ), (1 : (ZMod 7)ˣ)) ≠ (c₂ * c₂, d₃) := by decide
  have hs4 : ((1 : (ZMod 5)ˣ), (1 : (ZMod 7)ˣ)) ≠ (c₂ * c₂, d₃ * d₃) := by decide
  rw [modFiveSevenSmoothedBase_coord_one_one, modFiveSeven_shifted_coord c₂ d₃,
    Finsupp.single_eq_of_ne hs1, Finsupp.single_eq_of_ne hs2,
    Finsupp.single_eq_of_ne hs3, Finsupp.single_eq_of_ne hs4] at hcoord
  norm_num at hcoord
end SiegelTensorProducer

/-! ### 6. Sharpness Counterexamples: Diagonal Action Failure and Non-Unit $U_p$ Obstructions -/

section SharpnessCounterexamples
/-- Diagonal quadratic action $g \bullet z \coloneqq g^2 z$ of $(\mathbb{Z}/5\mathbb{Z})^\times$. -/
def modFiveDiagAct (g : (ZMod 5)ˣ) (z : ZMod 5) : ZMod 5 := ((g ^ 2 : (ZMod 5)ˣ) : ZMod 5) * z
/-- `modFiveDiagAct` satisfies diagonal equivariance $g \bullet (x y) = (g \cdot x)(g \cdot y)$. -/
theorem modFiveDiagAct_equivariant (g : (ZMod 5)ˣ) (x y : ZMod 5) :
    modFiveDiagAct g (LinearMap.mul (ZMod 5) (ZMod 5) x y) =
      LinearMap.mul (ZMod 5) (ZMod 5) (g • x) (g • y) := by
  simp only [modFiveDiagAct, LinearMap.mul_apply', Units.smul_def, smul_eq_mul,
    Units.val_pow_eq_pow_val]
  ring
/-- **Sharpness #1A**: `modFiveDiagAct` fails first-factor equivariance ($2^2 = 4 \neq 2$). -/
theorem modFiveDiagAct_fails_left_factor :
    modFiveDiagAct (⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ)
      (LinearMap.mul (ZMod 5) (ZMod 5) 1 1) ≠
    LinearMap.mul (ZMod 5) (ZMod 5)
      ((⟨2, 3, by decide, by decide⟩ : (ZMod 5)ˣ) • (1 : ZMod 5)) 1 := by decide
/-- **Sharpness #1B**: no single-group action of $(\mathbb{Z}/5\mathbb{Z})^\times$ on
$\mathbb{Z}/5\mathbb{Z}$ satisfies both diagonal and first-factor equivariance. -/
theorem no_single_group_action_both_diag_and_left_modFive :
    ¬ ∃ act : (ZMod 5)ˣ → ZMod 5 → ZMod 5,
      (∀ (g : (ZMod 5)ˣ) (x y : ZMod 5), act g (LinearMap.mul (ZMod 5) (ZMod 5) x y) =
        LinearMap.mul (ZMod 5) (ZMod 5) (g • x) (g • y)) ∧
      (∀ (g : (ZMod 5)ˣ) (x y : ZMod 5), act g (LinearMap.mul (ZMod 5) (ZMod 5) x y) =
        LinearMap.mul (ZMod 5) (ZMod 5) (g • x) y) := by
  rintro ⟨act, hdiag, hleft⟩
  let g₂ : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  have heq : LinearMap.mul (ZMod 5) (ZMod 5) (g₂ • (1 : ZMod 5)) (g₂ • (1 : ZMod 5)) =
      LinearMap.mul (ZMod 5) (ZMod 5) (g₂ • (1 : ZMod 5)) 1 :=
    (hdiag g₂ 1 1).symm.trans (hleft g₂ 1 1)
  revert heq
  decide
/-- Non-ordinary $\alpha_p = 0$ tower witness over $\mathbb{Z}$ with $z_0 = 1$, $z_{n+1} = 0$. -/
theorem zero_up_eigenvalue_tower_isUpTowerSequence :
    IsUpTowerSequence (fun _ : ℕ => (0 : ℤ →ₗ[ℤ] ℤ)) (fun _ : ℕ => (0 : ℤ →ₗ[ℤ] ℤ))
      (fun n : ℕ => if n = 0 then (1 : ℤ) else 0) ∧
    ∀ n : ℕ, (0 : ℤ →ₗ[ℤ] ℤ) (if n = 0 then (1 : ℤ) else 0) =
      (0 : ℤ) • (if n = 0 then (1 : ℤ) else 0) := by
  refine ⟨fun _ => rfl, fun _ => ?_⟩
  rw [LinearMap.zero_apply, zero_smul]
/-- **Sharpness #2A ($\alpha_p = 0$ Obstruction)**: if $N_0 = 0$ and $z_0 \neq 0$, no
$\widetilde{z} \in \varprojlim K_k$ satisfies $\widetilde{z}_0 = z_0$. -/
theorem zero_up_eigenvalue_obstructs_norm_stabilization {R : Type*} [CommRing R] {K : ℕ → Type*}
    [∀ n, AddCommGroup (K n)] [∀ n, Module R (K n)] {N : ∀ n : ℕ, K (n + 1) →ₗ[R] K n}
    (hN0 : N 0 = 0) {z₀ : K 0} (hz₀ : z₀ ≠ 0) :
    ¬ ∃ z_tilde ∈ normCompatibleSubmodule R K N, z_tilde 0 = z₀ := by
  rintro ⟨z_tilde, hmem, hz0_eq⟩
  have hstep := hmem 0
  rw [hN0, LinearMap.zero_apply, hz0_eq] at hstep
  exact hz₀ hstep.symm
/-- **Sharpness #2B ($\alpha_p = 5 \notin \mathbb{Z}^\times$ Obstruction)**: over $\mathbb{Z}$ with
$N_n = \mathrm{id}$, $U_p(x) = 5 x$, $z_n = 5^n$, no integral scalar rescaling stabilizes $z$. -/
theorem nonunit_five_int_up_obstructs_integral_stabilization :
    IsUpTowerSequence (fun _ : ℕ => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
      (fun _ : ℕ => (5 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) (fun n : ℕ => (5 : ℤ) ^ n) ∧
    ¬ ∃ c : ℕ → ℤ, (fun n : ℕ => c n * (5 : ℤ) ^ n) ∈
      normCompatibleSubmodule ℤ (fun _ : ℕ => ℤ) (fun _ : ℕ => LinearMap.id) ∧
      c 0 * (5 : ℤ) ^ 0 = 1 := by
  refine ⟨fun n => ?_, ?_⟩
  · simp only [LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul, pow_succ']
  · rintro ⟨c, hmem, hc0⟩
    have hstep := hmem 0
    simp only [LinearMap.id_apply] at hstep
    rw [hc0] at hstep
    omega
end SharpnessCounterexamples

end NumberTheory.Iwasawa.KatoSyntomic.SteinbergNormTower
