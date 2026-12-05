module

public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.IndexPairing.DixmierState
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.LipNorm
public import PaperLib.Analysis.OperatorAlgebras.NoncommutativeGeometry.SpectralTriple.Basic

import TauCeti.Analysis.InnerProductSpace.LinearPMap.PairShift

/-!
# Spectral Summability, Connes Extended Lip-Seminorms, and Dixmier Integration

Bridges Connes's unbounded spectral triples `(A, H, D)` with Rieffel's extended Lip-seminorms,
spectral summability of `W_D = (1 + D²)⁻¹`, Connes–Dixmier tracial states, and `ℓ²(ℕ, ℂ)` diagonal
witnesses (`sqrtDiagSpectralTriple` vs `sqrtLogDiagSpectralTriple`).

## Main declarations

* `TauCeti.connesExtendedLipSeminorm`, `TauCeti.SpectralTriple.extendedLipSeminorm`
* `TauCeti.SpectralTriple.resolventWeight`, `TauCeti.SpectralTriple.IsTwoInftySummable`,
  `TauCeti.SpectralTriple.IsTwoSchattenSummable`
* `TauCeti.SpectralTriple.dixmierFunctional`, `TauCeti.SpectralTriple.dixmierState`,
  `TauCeti.sqrtDiagSpectralTriple`, `TauCeti.sqrtLogDiagSpectralTriple`
-/

public section
noncomputable section

open Complex Filter Topology ContinuousLinearMap CStarAlgebra
open scoped ENNReal NNReal InnerProductSpace ComplexStarModule ComplexOrder lp

namespace TauCeti
open OperatorIdealFamily

section ConnesExtendedLipSeminorm
variable {B H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- **Connes's extended Lip-seminorm** `L_{D, π}` bundled as an `ExtendedLipSeminorm B`. -/
def connesExtendedLipSeminorm [NonUnitalSeminormedRing B] [Module ℂ B] [StarRing B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) : ExtendedLipSeminorm B where
  toFun b := connesLipENorm π D hD.dense_domain b
  map_zero' := connesLipENorm_zero π D hD.dense_domain
  map_add_le' := connesLipENorm_add_le π D hD.dense_domain
  map_smul_eq_mul' c b := by rw [connesLipENorm_smul π D hD.dense_domain c b, eNorm_eq_nnNorm]
  map_star' := connesLipENorm_star π hD

/-- Evaluation of `connesExtendedLipSeminorm π hD` at `b` equals `connesLipENorm π D _ b`. -/
@[simp, grind =] theorem connesExtendedLipSeminorm_apply [NonUnitalSeminormedRing B] [Module ℂ B]
    [StarRing B] (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (b : B) :
    connesExtendedLipSeminorm π hD b = connesLipENorm π D hD.dense_domain b := by
  rw [connesExtendedLipSeminorm]; rfl

/-- On any complex `C⋆`-algebra `B`, `connesExtendedLipSeminorm π hD` satisfies Leibniz. -/
theorem isLeibniz_connesExtendedLipSeminorm [NonUnitalCStarAlgebra B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) :
    (connesExtendedLipSeminorm π hD).IsLeibniz := fun a b ↦ by
  simpa [eNorm_eq_nnNorm] using connesLipENorm_mul_le π D hD.dense_domain a b

/-- `connesExtendedLipSeminorm π hD` vanishes on `1` when `D.Intertwines D (π 1)`. -/
theorem vanishesOnScalars_connesExtendedLipSeminorm [CStarAlgebra B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D)
    (hc : D.Intertwines D (π 1)) : (connesExtendedLipSeminorm π hD).VanishesOnScalars := by
  rw [ExtendedLipSeminorm.vanishesOnScalars_iff, connesExtendedLipSeminorm_apply]
  exact connesLipENorm_eq_zero_of_commute π D hD.dense_domain hc

/-- `connesExtendedLipSeminorm π hD` vanishes on `1` when `π 1 = 1`. -/
theorem vanishesOnScalars_connesExtendedLipSeminorm_of_map_one [CStarAlgebra B]
    (π : B →⋆ₙₐ[ℂ] H →L[ℂ] H) {D : H →ₗ.[ℂ] H} (hD : IsSelfAdjoint D) (hπ : π 1 = 1) :
    (connesExtendedLipSeminorm π hD).VanishesOnScalars :=
  vanishesOnScalars_connesExtendedLipSeminorm π hD (hπ ▸ D.intertwines_id)
end ConnesExtendedLipSeminorm

namespace SpectralTriple
section ExtendedLipSeminorm
variable {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- The **extended Lip-seminorm** `a ↦ ‖[D, π(a)]_ext‖₊` induced by a spectral triple `S` on `A`. -/
def extendedLipSeminorm [NonUnitalSeminormedRing A] [StarRing A] [Module ℂ A]
    (S : SpectralTriple A H) : ExtendedLipSeminorm A :=
  connesExtendedLipSeminorm S.rep S.isSelfAdjoint_dirac

/-- Definitional equation for `S.extendedLipSeminorm` via `connesExtendedLipSeminorm`. -/
theorem extendedLipSeminorm_def [NonUnitalSeminormedRing A] [StarRing A] [Module ℂ A]
    (S : SpectralTriple A H) :
    S.extendedLipSeminorm = connesExtendedLipSeminorm S.rep S.isSelfAdjoint_dirac := by
  rw [extendedLipSeminorm]

/-- Evaluation of `S.extendedLipSeminorm` at `a` equals `(‖S.commutator a‖₊ : ℝ≥0∞)`. -/
@[simp, grind =] theorem extendedLipSeminorm_apply [NonUnitalSeminormedRing A] [StarRing A]
    [Module ℂ A] (S : SpectralTriple A H) (a : A) :
    S.extendedLipSeminorm a = (‖S.commutator a‖₊ : ℝ≥0∞) := by
  rw [extendedLipSeminorm_def, connesExtendedLipSeminorm_apply,
    connesLipENorm_of_isOperatorLipschitz S.rep S.dirac S.dense_domain
      (S.isOperatorLipschitz_rep a), ← S.commutator_def]

/-- Every element of `A` lies in the Lipschitz domain of `S.extendedLipSeminorm`. -/
theorem extendedLipSeminorm_lt_top [NonUnitalSeminormedRing A] [StarRing A] [Module ℂ A]
    (S : SpectralTriple A H) (a : A) : S.extendedLipSeminorm a < ⊤ := by simp

/-- On a `C⋆`-algebra `A`, `S.extendedLipSeminorm` satisfies the Leibniz inequality. -/
theorem isLeibniz_extendedLipSeminorm [NonUnitalCStarAlgebra A] (S : SpectralTriple A H) :
    S.extendedLipSeminorm.IsLeibniz :=
  isLeibniz_connesExtendedLipSeminorm S.rep S.isSelfAdjoint_dirac

/-- `S.extendedLipSeminorm` vanishes on `1` when `S.dirac.Intertwines S.dirac (S.rep 1)`. -/
theorem vanishesOnScalars_extendedLipSeminorm [CStarAlgebra A] (S : SpectralTriple A H)
    (hc : S.dirac.Intertwines S.dirac (S.rep 1)) : S.extendedLipSeminorm.VanishesOnScalars :=
  vanishesOnScalars_connesExtendedLipSeminorm S.rep S.isSelfAdjoint_dirac hc

/-- On a unital `C⋆`-algebra `A`, `S.extendedLipSeminorm` vanishes on `1` when `S.rep 1 = 1`. -/
theorem vanishesOnScalars_extendedLipSeminorm_of_map_one [CStarAlgebra A] (S : SpectralTriple A H)
    (hπ : S.rep 1 = 1) : S.extendedLipSeminorm.VanishesOnScalars :=
  vanishesOnScalars_connesExtendedLipSeminorm_of_map_one S.rep S.isSelfAdjoint_dirac hπ
end ExtendedLipSeminorm
end SpectralTriple

namespace SpectralTriple
section Summability
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (S : SpectralTriple A H)
/-- The positive **resolvent weight** `W_D := (1 + D²)⁻¹ = R_{-i} R_i` of a spectral triple `S`. -/
def resolventWeight : H →L[ℂ] H := S.dirac.invOneAddSq

/-- Definitional equation for `S.resolventWeight` as `S.dirac.invOneAddSq`. -/
theorem resolventWeight_def : S.resolventWeight = S.dirac.invOneAddSq := by rw [resolventWeight]

/-- Pointwise evaluation `S.resolventWeight x = R_{-i} (R_i x)` on `H`. -/
@[simp, grind =] theorem resolventWeight_apply (x : H) :
    S.resolventWeight x = S.dirac.resolvent (-I) (S.dirac.resolvent I x) := by
  rw [resolventWeight_def, LinearPMap.invOneAddSq_apply]

/-- Factorization `W_D = R_{-i} * R_i` in `H →L[ℂ] H`. -/
theorem resolventWeight_eq_resolvent_neg_I_mul :
    S.resolventWeight = S.dirac.resolvent (-I) * S.dirac.resolvent I := by
  rw [resolventWeight_def, LinearPMap.invOneAddSq_def, mul_def]

/-- Commuted factorization `W_D = R_i * R_{-i}` in `H →L[ℂ] H`. -/
theorem resolventWeight_eq_resolvent_I_mul :
    S.resolventWeight = S.dirac.resolvent I * S.dirac.resolvent (-I) := by
  rw [resolventWeight_def, S.dirac.invOneAddSq_eq_resolvent_I_comp
    S.isSelfAdjoint_dirac.I_mem_resolventSet S.isSelfAdjoint_dirac.neg_I_mem_resolventSet, mul_def]

/-- The resolvent weight `W_D = (1 + D²)⁻¹` is a positive bounded operator on `H`. -/
theorem isPositive_resolventWeight : S.resolventWeight.IsPositive := by
  rw [resolventWeight_def]; exact S.isSelfAdjoint_dirac.isPositive_invOneAddSq

/-- The resolvent weight `W_D = (1 + D²)⁻¹` is self-adjoint. -/
theorem isSelfAdjoint_resolventWeight : IsSelfAdjoint S.resolventWeight :=
  S.isPositive_resolventWeight.isSelfAdjoint

/-- For a compact spectral triple `S`, `S.resolventWeight` is a compact operator. -/
theorem IsCompact.isCompactOperator_resolventWeight {S : SpectralTriple A H} (hS : S.IsCompact) :
    IsCompactOperator S.resolventWeight := by
  rw [resolventWeight_def]
  exact hS.isCompactOperator_invOneAddSq S.isSelfAdjoint_dirac.I_mem_resolventSet

/-- Unitary conjugation commutes with forming the resolvent weight `W_D`. -/
@[simp] theorem conj_resolventWeight {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') :
    (S.conj U).resolventWeight = U.conjStarAlgEquiv S.resolventWeight := by
  rw [resolventWeight_eq_resolvent_neg_I_mul, resolventWeight_eq_resolvent_neg_I_mul, conj_dirac,
    LinearPMap.resolvent_unitaryConj U S.isSelfAdjoint_dirac.neg_I_mem_resolventSet,
    LinearPMap.resolvent_unitaryConj U S.isSelfAdjoint_dirac.I_mem_resolventSet, map_mul]

/-- `S` is **`(2, ∞)`-summable** if `S` is compact and `S.resolventWeight ∈ L^(1,∞)`. -/
def IsTwoInftySummable : Prop :=
  S.IsCompact ∧ S.resolventWeight ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule

/-- Definitional equality for `S.IsTwoInftySummable`. -/
theorem isTwoInftySummable_def : S.IsTwoInftySummable =
    (S.IsCompact ∧ S.resolventWeight ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule) := by
  rw [IsTwoInftySummable]

/-- Characterization of `(2, ∞)`-summability as compactness plus `W_D ∈ L^(1,∞)`. -/
@[grind =] theorem isTwoInftySummable_iff : S.IsTwoInftySummable ↔
    S.IsCompact ∧ S.resolventWeight ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule := by
  rw [IsTwoInftySummable]

/-- Every `(2, ∞)`-summable spectral triple is compact. -/
theorem IsTwoInftySummable.isCompact {S : SpectralTriple A H} (hS : S.IsTwoInftySummable) :
    S.IsCompact := hS.1

/-- The resolvent weight of a `(2, ∞)`-summable spectral triple lies in `L^(1,∞)`. -/
theorem IsTwoInftySummable.mem_logarithmic {S : SpectralTriple A H} (hS : S.IsTwoInftySummable) :
    S.resolventWeight ∈ ((logarithmic ℂ).operatorGauge H H).finiteSubmodule := hS.2

/-- `(2, ∞)`-summability of a spectral triple is invariant under unitary conjugation. -/
@[simp] theorem isTwoInftySummable_conj_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') :
    (S.conj U).IsTwoInftySummable ↔ S.IsTwoInftySummable := by
  rw [isTwoInftySummable_iff, isTwoInftySummable_iff, S.isCompact_conj_iff U,
    S.conj_resolventWeight U, U.conjStarAlgEquiv_mem_finiteSubmodule_logarithmic_iff]

/-- `S` is **`2p`-Schatten summable** (`1 ≤ p`) if `S` is compact and `S.resolventWeight ∈ S_p`. -/
def IsTwoSchattenSummable (p : ℝ) (hp : 1 ≤ p) : Prop :=
  S.IsCompact ∧ S.resolventWeight ∈ ((schatten ℂ p hp).operatorGauge H H).finiteSubmodule

/-- Definitional equality for `S.IsTwoSchattenSummable p hp`. -/
theorem isTwoSchattenSummable_def (p : ℝ) (hp : 1 ≤ p) : S.IsTwoSchattenSummable p hp =
    (S.IsCompact ∧ S.resolventWeight ∈ ((schatten ℂ p hp).operatorGauge H H).finiteSubmodule) := by
  rw [IsTwoSchattenSummable]

/-- Characterization of `2p`-Schatten summability as compactness plus `W_D ∈ S_p`. -/
@[grind =] theorem isTwoSchattenSummable_iff (p : ℝ) (hp : 1 ≤ p) : S.IsTwoSchattenSummable p hp ↔
    S.IsCompact ∧ S.resolventWeight ∈ ((schatten ℂ p hp).operatorGauge H H).finiteSubmodule := by
  rw [IsTwoSchattenSummable]

/-- Every `2p`-Schatten summable spectral triple (`1 ≤ p`) is compact. -/
theorem IsTwoSchattenSummable.isCompact {S : SpectralTriple A H} {p : ℝ} {hp : 1 ≤ p}
    (hS : S.IsTwoSchattenSummable p hp) : S.IsCompact := hS.1

/-- The resolvent weight of a `2p`-Schatten summable spectral triple lies in `S_p`. -/
theorem IsTwoSchattenSummable.mem_schatten {S : SpectralTriple A H} {p : ℝ} {hp : 1 ≤ p}
    (hS : S.IsTwoSchattenSummable p hp) :
    S.resolventWeight ∈ ((schatten ℂ p hp).operatorGauge H H).finiteSubmodule := hS.2

/-- **Monotonicity of `2p`-Schatten summability**: `1 ≤ p ≤ q` implies `S_p ⊆ S_q` summability. -/
theorem IsTwoSchattenSummable.mono {S : SpectralTriple A H} {p q : ℝ} {hp : 1 ≤ p}
    (hq : 1 ≤ q) (hpq : p ≤ q) (hS : S.IsTwoSchattenSummable p hp) :
    S.IsTwoSchattenSummable q hq :=
  ⟨hS.1, finiteSubmodule_schatten_le_of_le H H hp hq hpq hS.2⟩

/-- **Trace-class bridge**: `2`-Schatten summability (`p = 1`) implies `(2, ∞)`-summability. -/
theorem IsTwoSchattenSummable.isTwoInftySummable {S : SpectralTriple A H}
    (hS : S.IsTwoSchattenSummable 1 le_rfl) : S.IsTwoInftySummable := by
  refine ⟨hS.1, finiteSubmodule_traceClass_le_logarithmic H H ?_⟩
  have hmem := hS.2; rwa [schatten_one] at hmem

/-- `2p`-Schatten summability of a spectral triple is invariant under unitary conjugation. -/
@[simp] theorem isTwoSchattenSummable_conj_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') (p : ℝ) (hp : 1 ≤ p) :
    (S.conj U).IsTwoSchattenSummable p hp ↔ S.IsTwoSchattenSummable p hp := by
  rw [isTwoSchattenSummable_iff, isTwoSchattenSummable_iff, S.isCompact_conj_iff U,
    S.conj_resolventWeight U, OperatorGauge.mem_finiteSubmodule, OperatorGauge.mem_finiteSubmodule,
    operatorGauge_apply, operatorGauge_apply, schatten_def, schatten_def,
    SymmetricGauge.operatorIdealFamily_gauge, SymmetricGauge.operatorIdealFamily_gauge,
    show (SymmetricGauge.lpGauge p hp).opGauge (U.conjStarAlgEquiv S.resolventWeight) =
        (SymmetricGauge.lpGauge p hp).opGauge S.resolventWeight from
      (SymmetricGauge.lpGauge p hp).opGauge_eq_of_sameSingularValues
        (sameSingularValues_comp_linearIsometryEquiv S.resolventWeight U.symm U)]
end Summability
end SpectralTriple

namespace EvenSpectralTriple
section Summability
variable {A H : Type*} [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (E : EvenSpectralTriple A H)
/-- An even spectral triple `E` is **`(2, ∞)`-summable** when `E.toSpectralTriple` is. -/
def IsTwoInftySummable : Prop := E.toSpectralTriple.IsTwoInftySummable

/-- Definitional equality for `EvenSpectralTriple.IsTwoInftySummable`. -/
theorem isTwoInftySummable_def :
    E.IsTwoInftySummable = E.toSpectralTriple.IsTwoInftySummable := by rw [IsTwoInftySummable]

/-- An even spectral triple is `(2, ∞)`-summable iff its underlying spectral triple is. -/
@[grind =] theorem isTwoInftySummable_iff :
    E.IsTwoInftySummable ↔ E.toSpectralTriple.IsTwoInftySummable := by rw [IsTwoInftySummable]

/-- `(2, ∞)`-summability of an even spectral triple is invariant under unitary conjugation. -/
@[simp] theorem isTwoInftySummable_conj_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') :
    (E.conj U).IsTwoInftySummable ↔ E.IsTwoInftySummable := by
  rw [isTwoInftySummable_iff, isTwoInftySummable_iff, conj_toSpectralTriple,
    E.toSpectralTriple.isTwoInftySummable_conj_iff U]

/-- `E : EvenSpectralTriple A H` is **`2p`-Schatten summable** when `E.toSpectralTriple` is. -/
def IsTwoSchattenSummable (p : ℝ) (hp : 1 ≤ p) : Prop :=
  E.toSpectralTriple.IsTwoSchattenSummable p hp

/-- Definitional equality for `EvenSpectralTriple.IsTwoSchattenSummable`. -/
theorem isTwoSchattenSummable_def (p : ℝ) (hp : 1 ≤ p) :
    E.IsTwoSchattenSummable p hp = E.toSpectralTriple.IsTwoSchattenSummable p hp := by
  rw [IsTwoSchattenSummable]

/-- An even spectral triple is `2p`-Schatten summable iff its underlying spectral triple is. -/
@[grind =] theorem isTwoSchattenSummable_iff (p : ℝ) (hp : 1 ≤ p) :
    E.IsTwoSchattenSummable p hp ↔ E.toSpectralTriple.IsTwoSchattenSummable p hp := by
  rw [IsTwoSchattenSummable]

/-- `2p`-Schatten summability of an even spectral triple is invariant under unitary conjugation. -/
@[simp] theorem isTwoSchattenSummable_conj_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] (U : H ≃ₗᵢ[ℂ] H') (p : ℝ) (hp : 1 ≤ p) :
    (E.conj U).IsTwoSchattenSummable p hp ↔ E.IsTwoSchattenSummable p hp := by
  rw [isTwoSchattenSummable_iff, isTwoSchattenSummable_iff, conj_toSpectralTriple,
    E.toSpectralTriple.isTwoSchattenSummable_conj_iff U p hp]
end Summability
end EvenSpectralTriple

namespace SpectralTriple
section DixmierIntegration
variable {A H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
section NonUnitalNonAssocSemiring
variable [NonUnitalNonAssocSemiring A] [Module ℂ A] [Star A]
/-- **Resolvent square commutator identity**: for every spectral triple `S` and `b : A`,
`[W_D, π(b)] = W_D [D, π(b)]_ext R_i + R_{-i} [D, π(b)]_ext W_D`. -/
theorem resolventWeight_mul_rep_sub_rep_mul (S : SpectralTriple A H) (b : A) :
    S.resolventWeight * S.rep b - S.rep b * S.resolventWeight =
      S.resolventWeight * S.commutator b * S.dirac.resolvent I +
        S.dirac.resolvent (-I) * S.commutator b * S.resolventWeight := by
  have hcI := S.dirac.resolvent_mul_sub_mul_resolvent S.dense_domain (S.isOperatorLipschitz_rep b)
    S.isSelfAdjoint_dirac.I_mem_resolventSet
  have hcnI := S.dirac.resolvent_mul_sub_mul_resolvent S.dense_domain (S.isOperatorLipschitz_rep b)
    S.isSelfAdjoint_dirac.neg_I_mem_resolventSet
  rw [← S.commutator_def] at hcI hcnI
  set RI := S.dirac.resolvent I; set RnI := S.dirac.resolvent (-I)
  calc S.resolventWeight * S.rep b - S.rep b * S.resolventWeight
      = RnI * (RI * S.rep b - S.rep b * RI) + (RnI * S.rep b - S.rep b * RnI) * RI := by
          rw [S.resolventWeight_eq_resolvent_neg_I_mul]; noncomm_ring
    _ = RnI * (RI * S.commutator b * RI) + (RnI * S.commutator b * RnI) * RI := by rw [hcI, hcnI]
    _ = (RnI * RI) * S.commutator b * RI + RnI * S.commutator b * (RnI * RI) := by noncomm_ring
    _ = S.resolventWeight * S.commutator b * RI + RnI * S.commutator b * S.resolventWeight := by
          rw [← S.resolventWeight_eq_resolvent_neg_I_mul]

/-- **Automatic Dixmier weight**: `IsTwoInftySummable` implies `IsDixmierWeight` for `W_D`. -/
theorem IsTwoInftySummable.isDixmierWeight {S : SpectralTriple A H} (hS : S.IsTwoInftySummable) :
    IsDixmierWeight S.rep S.resolventWeight := by
  rw [isDixmierWeight_iff]; refine ⟨S.isPositive_resolventWeight, hS.mem_logarithmic, fun b ↦ ?_⟩
  rw [S.resolventWeight_mul_rep_sub_rep_mul b]
  set T₁ := S.resolventWeight * (S.commutator b * S.dirac.resolvent I)
  set T₂ := (S.dirac.resolvent (-I) * S.commutator b) * S.resolventWeight
  have hK₁ : IsCompactOperator (S.commutator b * S.dirac.resolvent I) :=
    (hS.isCompact.isCompactOperator_resolvent S.isSelfAdjoint_dirac.I_mem_resolventSet).mul_left _
  have hK₂ : IsCompactOperator (S.dirac.resolvent (-I) * S.commutator b) :=
    (hS.isCompact.isCompactOperator_resolvent
      S.isSelfAdjoint_dirac.neg_I_mem_resolventSet).mul_right _
  have hsum := (tendsto_kyFanLogMean_comp_of_mem_logarithmic_of_isCompactOperator
    hS.mem_logarithmic hK₁).add
      (tendsto_kyFanLogMean_comp_left_of_isCompactOperator_of_mem_logarithmic hK₂
        hS.mem_logarithmic); rw [add_zero] at hsum; rw [mul_assoc S.resolventWeight]
  exact squeeze_zero (kyFanLogMean_nonneg (T₁ + T₂)) (kyFanLogMean_add_le T₁ T₂) hsum

/-- The **Connes–Dixmier linear functional** `a ↦ Tr_ω(π(a) (1 + D²)⁻¹)` of `S`. -/
def dixmierFunctional (S : SpectralTriple A H) {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (hS : S.IsTwoInftySummable) : A →ₗ[ℂ] ℂ :=
  connesDixmierFunctional hω S.rep hS.mem_logarithmic

/-- Definitional equation for `S.dixmierFunctional` via `connesDixmierFunctional`. -/
theorem dixmierFunctional_def (S : SpectralTriple A H) {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (hS : S.IsTwoInftySummable) :
    S.dixmierFunctional hω hS = connesDixmierFunctional hω S.rep hS.mem_logarithmic := by
  rw [dixmierFunctional]

/-- Evaluation of `S.dixmierFunctional hω hS` at `a` equals `Tr_ω(π(a) W_D)`. -/
@[simp, grind =] theorem dixmierFunctional_apply (S : SpectralTriple A H) {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (hS : S.IsTwoInftySummable) (a : A) :
    S.dixmierFunctional hω hS a = complexDixmierTrace ω (S.rep a * S.resolventWeight) := by
  rw [dixmierFunctional_def, connesDixmierFunctional_apply]

/-- Involutive compatibility `S.dixmierFunctional hω hS (star a) = star (...)`. -/
theorem dixmierFunctional_star (S : SpectralTriple A H) {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (hS : S.IsTwoInftySummable) (a : A) :
    S.dixmierFunctional hω hS (star a) = star (S.dixmierFunctional hω hS a) :=
  connesDixmierFunctional_star hω S.rep hS.isDixmierWeight a

/-- Symmetrized square formula `S.dixmierFunctional hω hS (star a * a) = Tr_ω(W_D^{1/2} ...)`. -/
theorem dixmierFunctional_star_mul_self_eq (S : SpectralTriple A H) {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (hS : S.IsTwoInftySummable) (a : A) :
    S.dixmierFunctional hω hS (star a * a) = complexDixmierTrace ω
      (CFC.sqrt S.resolventWeight * S.rep (star a * a) * CFC.sqrt S.resolventWeight) :=
  connesDixmierFunctional_star_mul_self_eq hω S.rep hS.isDixmierWeight a

/-- Algebraic positivity `0 ≤ S.dixmierFunctional hω hS (star a * a)`. -/
theorem dixmierFunctional_star_mul_self_nonneg (S : SpectralTriple A H) {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (hS : S.IsTwoInftySummable) (a : A) :
    0 ≤ S.dixmierFunctional hω hS (star a * a) :=
  connesDixmierFunctional_star_mul_self_nonneg hω S.rep hS.isDixmierWeight a

/-- Ideal norm bound `‖S.dixmierFunctional hω hS a‖ ≤ ‖S.rep a‖ * dixmierTrace ω W_D`. -/
theorem norm_dixmierFunctional_le (S : SpectralTriple A H) {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (hS : S.IsTwoInftySummable) (a : A) :
    ‖S.dixmierFunctional hω hS a‖ ≤ ‖S.rep a‖ * dixmierTrace ω S.resolventWeight :=
  norm_connesDixmierFunctional_le hω S.rep hS.mem_logarithmic a
end NonUnitalNonAssocSemiring
/-- **Traciality**: `S.dixmierFunctional hω hS (a * b) = S.dixmierFunctional hω hS (b * a)`. -/
theorem dixmierFunctional_mul_comm [NonUnitalSemiring A] [Module ℂ A] [Star A]
    (S : SpectralTriple A H) {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (hS : S.IsTwoInftySummable) (a b : A) :
    S.dixmierFunctional hω hS (a * b) = S.dixmierFunctional hω hS (b * a) :=
  connesDixmierFunctional_mul_comm hω S.rep hS.isDixmierWeight a b

/-- The Connes–Dixmier functional of `S` bundled as a `TauCeti.StarPositiveFunctional A`. -/
def dixmierStarPositiveFunctional [NonUnitalRing A] [Module ℂ A] [StarRing A]
    (S : SpectralTriple A H) {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (hS : S.IsTwoInftySummable) : StarPositiveFunctional A :=
  connesDixmierStarPositiveFunctional hω S.rep hS.isDixmierWeight

/-- Definitional equation for `S.dixmierStarPositiveFunctional`. -/
theorem dixmierStarPositiveFunctional_def [NonUnitalRing A] [Module ℂ A] [StarRing A]
    (S : SpectralTriple A H) {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (hS : S.IsTwoInftySummable) : S.dixmierStarPositiveFunctional hω hS =
      connesDixmierStarPositiveFunctional hω S.rep hS.isDixmierWeight := by
  rw [dixmierStarPositiveFunctional]

/-- Evaluation of `S.dixmierStarPositiveFunctional hω hS` at `a` equals `Tr_ω(π(a) W_D)`. -/
@[simp, grind =] theorem dixmierStarPositiveFunctional_apply [NonUnitalRing A] [Module ℂ A]
    [StarRing A] (S : SpectralTriple A H) {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (hS : S.IsTwoInftySummable) (a : A) : S.dixmierStarPositiveFunctional hω hS a =
      complexDixmierTrace ω (S.rep a * S.resolventWeight) := by
  rw [dixmierStarPositiveFunctional_def, connesDixmierStarPositiveFunctional_apply]

/-- The Connes–Dixmier functional of `S` over a `C⋆`-algebra `A` bundled in `WeakDual ℂ A`. -/
def dixmierState [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : SpectralTriple A H) {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (hS : S.IsTwoInftySummable) : WeakDual ℂ A :=
  connesDixmierState hω S.rep hS.isDixmierWeight

/-- Definitional equation for `S.dixmierState` via `connesDixmierState`. -/
theorem dixmierState_def [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : SpectralTriple A H) {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (hS : S.IsTwoInftySummable) :
    S.dixmierState hω hS = connesDixmierState hω S.rep hS.isDixmierWeight := by rw [dixmierState]

/-- Evaluation of `S.dixmierState hω hS` at `a` equals `Tr_ω(π(a) W_D)`. -/
@[simp, grind =] theorem dixmierState_apply [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (S : SpectralTriple A H) {ω : GeneralizedLimit}
    (hω : ω.IsDilationInvariant) (hS : S.IsTwoInftySummable) (a : A) :
    S.dixmierState hω hS a = complexDixmierTrace ω (S.rep a * S.resolventWeight) := by
  rw [dixmierState_def, connesDixmierState_apply]

/-- **Connes–Dixmier tracial state**: `S.dixmierState hω hS ∈ stateSpace A` on normalized `S`. -/
theorem dixmierState_mem_stateSpace [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (S : SpectralTriple A H) {ω : GeneralizedLimit} (hω : ω.IsDilationInvariant)
    (hS : S.IsTwoInftySummable) (hπ : S.rep 1 = 1) (hW : dixmierTrace ω S.resolventWeight = 1) :
    S.dixmierState hω hS ∈ stateSpace A :=
  connesDixmierState_mem_stateSpace hω S.rep hS.isDixmierWeight hπ hW
end DixmierIntegration
end SpectralTriple

section DiagonalWitnesses
private abbrev scalarRepL2 : ℂ →⋆ₙₐ[ℂ] ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ) :=
  (StarAlgHom.ofId ℂ (ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ))).toNonUnitalStarAlgHom

private def realDiagPMap (d : ℕ → ℝ) : ℓ^2(ℕ, ℂ) →ₗ.[ℂ] ℓ^2(ℕ, ℂ) where
  domain := {
    carrier := {x | Memℓp (fun n : ℕ ↦ (d n : ℂ) * x n) 2}
    zero_mem' := by
      rw [Set.mem_ofPred_eq]; convert zero_memℓp (E := fun _ ↦ ℂ) (p := 2) using 1; ext; simp
    add_mem' hx hy := by
      rw [Set.mem_ofPred_eq] at hx hy ⊢; convert hx.add hy using 1; ext; simp [mul_add]
    smul_mem' c _ hx := by
      rw [Set.mem_ofPred_eq] at hx ⊢; convert hx.const_smul c using 1; ext; simp [mul_left_comm] }
  toFun := { toFun x := ⟨fun n : ℕ ↦ (d n : ℂ) * (x : ℓ^2(ℕ, ℂ)) n, x.2⟩
             map_add' _ _ := lp.ext (funext fun _ ↦ by
               simp only [Submodule.coe_add, lp.coeFn_add, Pi.add_apply, mul_add])
             map_smul' _ _ := lp.ext (funext fun _ ↦ by
               simp only [SetLike.val_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
                 RingHom.id_apply, mul_left_comm]) }

@[simp] private theorem realDiagPMap_apply_coe (d : ℕ → ℝ) (x : (realDiagPMap d).domain) (n : ℕ) :
    (realDiagPMap d x : ℓ^2(ℕ, ℂ)) n = (d n : ℂ) * (x : ℓ^2(ℕ, ℂ)) n := rfl

private theorem norm_ge_abs_im_sub_ofReal (d : ℝ) {z : ℂ} : |z.im| ≤ ‖z - (d : ℂ)‖ :=
  (show |z.im| = |(z - (d : ℂ)).im| by simp).trans_le (Complex.abs_im_le_norm _)

private def realDiagResolventSeq (d : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) : ℓ^∞(ℕ, ℂ) :=
  ⟨fun n ↦ (z - (d n : ℂ))⁻¹, memℓp_infty ⟨|z.im|⁻¹, by
    rintro _ ⟨n, rfl⟩; dsimp only; rw [norm_inv]
    exact inv_anti₀ (abs_pos.mpr hz) (norm_ge_abs_im_sub_ofReal (d n))⟩⟩

private theorem isResolventAt_realDiagPMap (d : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (realDiagPMap d).IsResolventAt z (lp.diagonalCLM (p := 2) (realDiagResolventSeq d hz)) := by
  set R := lp.diagonalCLM (p := 2) (realDiagResolventSeq d hz)
  have hne (n : ℕ) : z - (d n : ℂ) ≠ 0 := fun h ↦ not_le_of_gt (abs_pos.mpr hz)
    ((norm_ge_abs_im_sub_ofReal (d n)).trans_eq (by rw [h, norm_zero]))
  have hdom (y : ℓ^2(ℕ, ℂ)) : R y ∈ (realDiagPMap d).domain := by
    change Memℓp (fun n : ℕ ↦ (d n : ℂ) * (R y) n) 2
    rw [show (fun n : ℕ ↦ (d n : ℂ) * (R y) n) = z • (R y : ℕ → ℂ) - (y : ℕ → ℂ) by
      ext n; simp only [R, lp.diagonalCLM_apply, realDiagResolventSeq, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [show (d n : ℂ) * ((z - (d n : ℂ))⁻¹ * y n) = z * ((z - (d n : ℂ))⁻¹ * y n) -
        (z - (d n : ℂ)) * (z - (d n : ℂ))⁻¹ * y n by ring, mul_inv_cancel₀ (hne n), one_mul]]
    exact ((lp.memℓp (R y)).const_smul z).sub (lp.memℓp y)
  refine ⟨hdom, fun y ↦ lp.ext (funext fun n ↦ ?_), fun x ↦ lp.ext (funext fun n ↦ ?_)⟩
  · simp only [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      realDiagPMap_apply_coe, R, lp.diagonalCLM_apply, realDiagResolventSeq]
    rw [show z * ((z - (d n : ℂ))⁻¹ * y n) - (d n : ℂ) * ((z - (d n : ℂ))⁻¹ * y n) =
      (z - (d n : ℂ)) * (z - (d n : ℂ))⁻¹ * y n by ring, mul_inv_cancel₀ (hne n), one_mul]
  · simp only [R, lp.diagonalCLM_apply, realDiagResolventSeq, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, realDiagPMap_apply_coe]
    rw [show (z - (d n : ℂ))⁻¹ * (z * (x : ℓ^2(ℕ, ℂ)) n - (d n : ℂ) * (x : ℓ^2(ℕ, ℂ)) n) =
      (z - (d n : ℂ))⁻¹ * (z - (d n : ℂ)) * (x : ℓ^2(ℕ, ℂ)) n by ring, inv_mul_cancel₀ (hne n),
      one_mul]

private theorem isSelfAdjoint_realDiagPMap (d : ℕ → ℝ) : IsSelfAdjoint (realDiagPMap d) := by
  have hsym : (realDiagPMap d).IsFormalAdjoint (realDiagPMap d) := fun x y ↦ by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
    rw [realDiagPMap_apply_coe, realDiagPMap_apply_coe, ← smul_eq_mul, ← smul_eq_mul,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  have hsurj (s : ℂ) (hs : s.im ≠ 0) (φ : ℓ^2(ℕ, ℂ)) :
      ∃ ψ : (realDiagPMap d).domain, realDiagPMap d ψ + s • (ψ : ℓ^2(ℕ, ℂ)) = φ := by
    have hR := isResolventAt_realDiagPMap d (show (-s).im ≠ 0 by simpa using hs)
    exact ⟨⟨_, hR.mem_domain (-φ)⟩, by
      simpa only [neg_sub, neg_smul, sub_neg_eq_add, neg_neg, add_comm] using
        congrArg Neg.neg (hR.smul_sub_apply (-φ))⟩
  refine LinearPMap.isSelfAdjoint_of_surjective_addSub (realDiagPMap d) hsym
    (hsurj I (by simp)) fun φ ↦ ?_
  obtain ⟨ψ, hψ⟩ := hsurj (-I) (by simp) φ; exact ⟨ψ, by simpa [sub_eq_add_neg, neg_smul] using hψ⟩

private theorem resolvent_realDiagPMap_eq (d : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (realDiagPMap d).resolvent z = lp.diagonalCLM (p := 2) (realDiagResolventSeq d hz) :=
  LinearPMap.resolvent_eq_of_isResolventAt (isResolventAt_realDiagPMap d hz)

private theorem invOneAddSq_realDiagPMap_apply (d : ℕ → ℝ) (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    (realDiagPMap d).invOneAddSq x n = ((1 + (d n) ^ 2 : ℝ) : ℂ)⁻¹ * x n := by
  rw [LinearPMap.invOneAddSq_apply, resolvent_realDiagPMap_eq d (by simp : (-I : ℂ).im ≠ 0),
    resolvent_realDiagPMap_eq d (by simp : (I : ℂ).im ≠ 0), lp.diagonalCLM_apply,
    lp.diagonalCLM_apply]; dsimp only [realDiagResolventSeq]; rw [← mul_assoc, ← mul_inv]; congr 2
  rw [show (-I - (d n : ℂ)) * (I - (d n : ℂ)) = -(I * I) + (d n : ℂ) ^ 2 by ring, I_mul_I, neg_neg]
  push_cast; rfl

private theorem hasCompactResolvent_realDiagPMap {d : ℕ → ℝ} (hd_top : Tendsto d atTop atTop) :
    (realDiagPMap d).HasCompactResolvent := by
  have hI : (I : ℂ).im ≠ 0 := by simp
  refine LinearPMap.HasCompactResolvent.of_isCompactOperator_resolvent
    (isSelfAdjoint_realDiagPMap d).I_mem_resolventSet ?_
  rw [resolvent_realDiagPMap_eq d hI]
  refine lp.isCompactOperator_diagonalCLM _ (Nat.cofinite_eq_atTop ▸ ?_)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hd_top.inv_tendsto_atTop
  filter_upwards [hd_top.eventually_gt_atTop 0] with n hn
  dsimp only [realDiagResolventSeq]; rw [norm_inv]
  exact inv_anti₀ hn ((show d n = |(I - (d n : ℂ)).re| by simp [abs_of_pos hn]).trans_le
    (Complex.abs_re_le_norm _))

/-- The compact **diagonal spectral triple** over `ℂ` on `ℓ²(ℕ, ℂ)` (`d n → ∞`). -/
def diagonalSpectralTriple {d : ℕ → ℝ} (hd_top : Tendsto d atTop atTop) :
    SpectralTriple ℂ ℓ^2(ℕ, ℂ) :=
  SpectralTriple.ofHasCompactResolvent scalarRepL2 (realDiagPMap d) (isSelfAdjoint_realDiagPMap d)
    (fun z ↦ by
      rw [show scalarRepL2 z = z • (1 : ℓ^2(ℕ, ℂ) →L[ℂ] ℓ^2(ℕ, ℂ)) by
        simp [scalarRepL2, Algebra.algebraMap_eq_smul_one]]
      exact (LinearPMap.IsOperatorLipschitz.one (realDiagPMap d)).smul z)
    (hasCompactResolvent_realDiagPMap hd_top)

/-- Every `diagonalSpectralTriple hd_top` is compact. -/
theorem isCompact_diagonalSpectralTriple {d : ℕ → ℝ} (hd_top : Tendsto d atTop atTop) :
    (diagonalSpectralTriple hd_top).IsCompact := by
  rw [diagonalSpectralTriple]; exact SpectralTriple.isCompact_ofHasCompactResolvent _ _ _ _ _

/-- The representation of `diagonalSpectralTriple hd_top` maps `1 : ℂ` to the identity operator. -/
@[simp] theorem diagonalSpectralTriple_rep_one {d : ℕ → ℝ} (hd_top : Tendsto d atTop atTop) :
    (diagonalSpectralTriple hd_top).rep 1 = 1 := by
  rw [diagonalSpectralTriple]; exact map_one (StarAlgHom.ofId ℂ _)

/-- Coordinate formula for `(diagonalSpectralTriple hd_top).resolventWeight`. -/
@[grind =] theorem resolventWeight_diagonalSpectralTriple_apply {d : ℕ → ℝ}
    (hd_top : Tendsto d atTop atTop) (x : ℓ^2(ℕ, ℂ)) (n : ℕ) :
    (diagonalSpectralTriple hd_top).resolventWeight x n = ((1 + (d n) ^ 2 : ℝ) : ℂ)⁻¹ * x n := by
  rw [SpectralTriple.resolventWeight_def, diagonalSpectralTriple,
    SpectralTriple.ofHasCompactResolvent_dirac]; exact invOneAddSq_realDiagPMap_apply d x n

/-- **Canonical `(2, ∞)`-summable diagonal spectral triple** on `ℓ²(ℕ, ℂ)` with `d n = √n`. -/
def sqrtDiagSpectralTriple : SpectralTriple ℂ ℓ^2(ℕ, ℂ) :=
  diagonalSpectralTriple (d := fun n : ℕ ↦ Real.sqrt n)
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

/-- The resolvent weight of `sqrtDiagSpectralTriple` equals `harmonicDiagonalCLM`. -/
@[simp] theorem resolventWeight_sqrtDiagSpectralTriple :
    sqrtDiagSpectralTriple.resolventWeight = harmonicDiagonalCLM := by
  refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun n ↦ ?_)
  rw [show sqrtDiagSpectralTriple = diagonalSpectralTriple (d := fun n : ℕ ↦ Real.sqrt n) _ by
    rw [sqrtDiagSpectralTriple], resolventWeight_diagonalSpectralTriple_apply,
    harmonicDiagonalCLM_apply, Real.sq_sqrt (Nat.cast_nonneg n), add_comm]; push_cast; rfl

/-- `sqrtDiagSpectralTriple` is `(2, ∞)`-summable. -/
theorem isTwoInftySummable_sqrtDiagSpectralTriple : sqrtDiagSpectralTriple.IsTwoInftySummable := by
  rw [SpectralTriple.isTwoInftySummable_iff, resolventWeight_sqrtDiagSpectralTriple]
  exact ⟨by rw [sqrtDiagSpectralTriple]; exact isCompact_diagonalSpectralTriple _,
    harmonicDiagonalCLM_mem_logarithmic⟩

/-- Every generalized limit gives `dixmierTrace ω sqrtDiagSpectralTriple.resolventWeight = 1`. -/
theorem dixmierTrace_resolventWeight_sqrtDiagSpectralTriple (ω : GeneralizedLimit) :
    dixmierTrace ω sqrtDiagSpectralTriple.resolventWeight = 1 := by simp

private theorem singularValue_harmonicDiagonalCLM (n : ℕ) :
    (harmonicDiagonalCLM.singularValue n : ℝ) = ((n : ℝ) + 1)⁻¹ := by
  have hdiff := harmonicDiagonalCLM.kyFanGauge_succ n
  rw [kyFanGauge_harmonicDiagonalCLM, Finset.sum_range_succ,
    ← kyFanGauge_harmonicDiagonalCLM] at hdiff
  exact congrArg NNReal.toReal (add_left_cancel hdiff.symm)

/-- `sqrtDiagSpectralTriple` is `2p`-Schatten summable for every `p > 1`. -/
theorem isTwoSchattenSummable_sqrtDiagSpectralTriple {p : ℝ} (hp1 : 1 ≤ p) (hp : 1 < p) :
    sqrtDiagSpectralTriple.IsTwoSchattenSummable p hp1 := by
  rw [SpectralTriple.isTwoSchattenSummable_iff]; refine ⟨by
    rw [sqrtDiagSpectralTriple]; exact isCompact_diagonalSpectralTriple _, ?_⟩
  rw [resolventWeight_sqrtDiagSpectralTriple, mem_finiteSubmodule_schatten_iff,
    ← NNReal.summable_coe]
  rw [show (fun n : ℕ ↦ ((harmonicDiagonalCLM.singularValue n ^ p : ℝ≥0) : ℝ)) =
      fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ p by
    ext n; rw [NNReal.coe_rpow, singularValue_harmonicDiagonalCLM, Real.inv_rpow (by positivity),
      one_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]]
  exact (Real.summable_one_div_nat_add_rpow 1 p).2 hp

/-- `sqrtDiagSpectralTriple` is **not** `2`-Schatten summable (`p = 1`). -/
theorem not_isTwoSchattenSummable_one_sqrtDiagSpectralTriple :
    ¬ sqrtDiagSpectralTriple.IsTwoSchattenSummable 1 le_rfl := by
  rw [SpectralTriple.isTwoSchattenSummable_iff, resolventWeight_sqrtDiagSpectralTriple,
    mem_finiteSubmodule_schatten_iff, ← NNReal.summable_coe]; rintro ⟨-, hsum⟩
  rw [show (fun n : ℕ ↦ ((harmonicDiagonalCLM.singularValue n ^ (1 : ℝ) : ℝ≥0) : ℝ)) =
      fun n : ℕ ↦ 1 / |(n : ℝ) + 1| ^ (1 : ℝ) by
    ext n; rw [NNReal.coe_rpow, singularValue_harmonicDiagonalCLM, Real.rpow_one, Real.rpow_one,
      one_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]] at hsum
  exact lt_irrefl (1 : ℝ) ((Real.summable_one_div_nat_add_rpow 1 1).1 hsum)

/-- **Positive witness** on `ℓ²(ℕ, ℂ)` (`d n = √n`): `(2, ∞)`-summable, Dixmier trace `1`. -/
theorem exists_isTwoInftySummable_and_not_isTwoSchattenSummable_one :
    ∃ S : SpectralTriple ℂ ℓ^2(ℕ, ℂ),
      S.resolventWeight = harmonicDiagonalCLM ∧ S.IsTwoInftySummable ∧
      (∀ ω : GeneralizedLimit, dixmierTrace ω S.resolventWeight = 1) ∧
      (∀ p : ℝ, ∀ hp1 : 1 ≤ p, 1 < p → S.IsTwoSchattenSummable p hp1) ∧
      ¬ S.IsTwoSchattenSummable 1 le_rfl :=
  ⟨sqrtDiagSpectralTriple, resolventWeight_sqrtDiagSpectralTriple,
    isTwoInftySummable_sqrtDiagSpectralTriple, dixmierTrace_resolventWeight_sqrtDiagSpectralTriple,
    fun _ hp1 hp ↦ isTwoSchattenSummable_sqrtDiagSpectralTriple hp1 hp,
    not_isTwoSchattenSummable_one_sqrtDiagSpectralTriple⟩

private def logWeightReal (n : ℕ) : ℝ := (1 + Real.log ((n : ℝ) + 3))⁻¹

private theorem logWeightReal_nonneg (n : ℕ) : 0 ≤ logWeightReal n :=
  inv_nonneg.2 (by linarith [Real.log_natCast_add_pos (by norm_num : (1 : ℝ) < 3) n])

private theorem logWeightReal_antitone : Antitone logWeightReal := fun m _ hmk ↦
  inv_anti₀ (by linarith [Real.log_natCast_add_pos (by norm_num : (1 : ℝ) < 3) m])
    (add_le_add_right (Real.log_le_log (by positivity) (by gcongr)) 1)

private def logWeightEntry (n : ℕ) : ℝ≥0 := ⟨logWeightReal n, logWeightReal_nonneg n⟩

@[simp] private theorem coe_logWeightEntry (n : ℕ) : (logWeightEntry n : ℝ) = logWeightReal n := rfl

private theorem logWeightEntry_antitone : Antitone logWeightEntry := logWeightReal_antitone

/-- **Logarithmic diagonal spectral triple** (`d n = √(log (n + 3))`) on `ℓ²(ℕ, ℂ)`. -/
def sqrtLogDiagSpectralTriple : SpectralTriple ℂ ℓ^2(ℕ, ℂ) :=
  diagonalSpectralTriple (d := fun n : ℕ ↦ Real.sqrt (Real.log ((n : ℝ) + 3)))
    (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_natCast_add_atTop 3))

/-- `sqrtLogDiagSpectralTriple` is compact. -/
theorem isCompact_sqrtLogDiagSpectralTriple : sqrtLogDiagSpectralTriple.IsCompact := by
  rw [sqrtLogDiagSpectralTriple]; exact isCompact_diagonalSpectralTriple _

private theorem resolventWeight_sqrtLogDiagSpectralTriple_eq :
    sqrtLogDiagSpectralTriple.resolventWeight =
      lp.diagonalCLM (p := 2) (lp.ofAntitone ℂ logWeightEntry_antitone) := by
  refine ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun n ↦ ?_)
  rw [show sqrtLogDiagSpectralTriple = diagonalSpectralTriple _ by rw [sqrtLogDiagSpectralTriple],
    resolventWeight_diagonalSpectralTriple_apply, lp.diagonalCLM_apply, lp.ofAntitone_apply,
    coe_logWeightEntry, logWeightReal,
    Real.sq_sqrt (Real.log_natCast_add_pos (by norm_num : (1 : ℝ) < 3) n).le]; push_cast; rfl

/-- `sqrtLogDiagSpectralTriple` fails `(2, ∞)`-summability. -/
theorem not_isTwoInftySummable_sqrtLogDiagSpectralTriple :
    ¬ sqrtLogDiagSpectralTriple.IsTwoInftySummable := by
  rw [SpectralTriple.isTwoInftySummable_iff, resolventWeight_sqrtLogDiagSpectralTriple_eq,
    mem_finiteSubmodule_logarithmic_iff_bddAbove]; rintro ⟨-, C, hC⟩
  have hC0 : 0 ≤ C := (kyFanLogMean_nonneg _ 0).trans (hC ⟨0, rfl⟩)
  have h0 : Tendsto (fun N : ℕ ↦ 2 * Real.log ((N : ℝ) + 3) ^ 2 / ((N : ℝ) + 1)) atTop (𝓝 0) := by
    have h' := ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 2 one_ne_zero).comp
      (tendsto_atTop_add_const_right atTop 3 tendsto_natCast_atTop_atTop)).const_mul 2
    simp only [Function.comp_def, one_mul, mul_zero] at h'; exact h'.congr fun N ↦ by ring
  obtain ⟨N, hlog3_ge, hN⟩ := (((Real.tendsto_log_natCast_add_atTop 3).eventually_ge_atTop 1).and
    (h0.eventually (gt_mem_nhds (inv_pos.2 (by linarith : 0 < C + 1))))).exists
  have hmean := hC ⟨N, rfl⟩
  rw [kyFanLogMean_def, lp.kyFanGauge_diagonalCLM_ofAntitone, NNReal.coe_sum] at hmean
  simp_rw [coe_logWeightEntry] at hmean
  have hsum_ge : ((N : ℝ) + 1) * logWeightReal N ≤ ∑ j ∈ Finset.range (N + 1), logWeightReal j := by
    calc ((N : ℝ) + 1) * logWeightReal N = ∑ _j ∈ Finset.range (N + 1), logWeightReal N := by simp
      _ ≤ ∑ j ∈ Finset.range (N + 1), logWeightReal j := Finset.sum_le_sum fun j hj ↦
          logWeightReal_antitone (Nat.le_of_lt_succ (Finset.mem_range.1 hj))
  have hlog2 := Real.log_natCast_add_pos one_lt_two N
  have hlog23 : Real.log ((N : ℝ) + 2) ≤ Real.log ((N : ℝ) + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog3_pos : 0 < 1 + Real.log ((N : ℝ) + 3) := by linarith
  have h2 : (N : ℝ) + 1 ≤ C * (2 * Real.log ((N : ℝ) + 3) ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right
      (hsum_ge.trans ((div_le_iff₀ hlog2).1 hmean)) hlog3_pos.le
    rw [logWeightReal, mul_assoc, inv_mul_cancel₀ hlog3_pos.ne', mul_one, mul_assoc] at hmul
    have hprod : Real.log ((N : ℝ) + 2) * (1 + Real.log ((N : ℝ) + 3)) ≤
        2 * Real.log ((N : ℝ) + 3) ^ 2 := by nlinarith
    exact hmul.trans (mul_le_mul_of_nonneg_left hprod hC0)
  have hN' : (C + 1) * (2 * Real.log ((N : ℝ) + 3) ^ 2) < (N : ℝ) + 1 := by
    have hlt := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : (0 : ℝ) < N + 1)).1 hN)
      (by linarith : 0 < C + 1)
    rwa [← mul_assoc (C + 1) (C + 1)⁻¹, mul_inv_cancel₀ (by linarith : C + 1 ≠ 0), one_mul] at hlt
  nlinarith [sq_nonneg (Real.log ((N : ℝ) + 3))]

/-- **Negative witness**: `sqrtLogDiagSpectralTriple` is compact yet not `(2, ∞)`-summable. -/
theorem exists_isCompact_and_not_isTwoInftySummable :
    ∃ S : SpectralTriple ℂ ℓ^2(ℕ, ℂ), S.IsCompact ∧ ¬ S.IsTwoInftySummable :=
  ⟨sqrtLogDiagSpectralTriple, isCompact_sqrtLogDiagSpectralTriple,
    not_isTwoInftySummable_sqrtLogDiagSpectralTriple⟩
end DiagonalWitnesses
end TauCeti
end
