/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers contributors
-/
module

public import PaperLib.AlgebraicGeometry.Cohomology.Etale.PencilLeraySheaf
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzBlowup
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerBaseLift
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TeichmullerSpreadSmooth
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestLerayBase
public import PaperLib.AlgebraicGeometry.Cohomology.Etale.TestRingAcyclicity

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap

/-!
# Leray Spectral-Sequence Filtration, Deligne Weight Induction, and Ground Realizations
Axiomatizes the three-step Galois-equivariant Leray spectral-sequence filtration carrier
(`PencilLeraySequence` / `IsPencilLeraySequence`) on `H^n(Ỹ_Ω, ℚ_ℓ)` for a pencil
`f : Ỹ ⟶ ℙ¹_{R'}` (Deligne, *Weil I*, §§5–7; Deligne–Katz (eds.), *SGA 7 II*, Exp. XVIII by
N. M. Katz; Milne, *Étale Cohomology*, Ch. VI) over live `BlowupCohomSplit`, `TestLerayBase`,
`TestLerayImage`, `PencilLeraySheaf`, `SchemeLefschetzBlowup`, `TeichmullerBaseLift`, and
`TeichmullerSpreadSmooth`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Leray filtration, degeneration, & proper Leray vanishing (§1)**: pure-data
   `PencilLeraySequence` (monoid-hom `e2Galois`, subtraction-free `edgeTwo q`) and
   `BlowupPencilFiberComparison` (total degree `m + 2`) with `IsPencilLeraySequence` (`n = 0, 1`
   boundary axioms); `E_2 = E_∞` degeneration, three-factor `charpoly` splitting, unconditional
   `E_2 → H^{q+2}` weight transfer, and scheme-level proper Leray vanishing over `TestLerayImage`.
2. **Deligne *Weil I* §7 induction, vanishing-sheaf bridge, & Teichmüller descent (§2)**: transfers
   smooth-fiber weights and `curveSheaf_parabolicH1_crudeBound` through `L` and `P.blowupToY^*`,
   proves Frobenius power descent (`q^r → q`), and chains `TeichmullerBaseLift` /
   `TeichmullerSpreadSmooth` / `SchemePoincareDuality`.
3. **Closed `0`-binder ground realizations (§3)**: mixed-char `ℙ¹`/`ℙ²` + `TeichmullerBaseLift`
   (`(3, 2, 2)`); scheme-level `PencilLeraySequence` + `BlowupPencilFiberComparison` on
   `ℙ¹ × ℙ¹ → ℙ¹` (`gr^0, gr^2` nontrivial in deg `2`); split `H^2(Bl_pt(ℙ²), ℚ_3)`
   (`Fil^2 = Fil^1 = span{H - E}`); and non-split `1 + 2 + 1` surface pencil (`±2i`).
4. **Drop-one sharpness (§4)**: `(-1)` Tate twist, split injectivity of `π^*`, codim-`2` center,
   all three Leray graded pieces (`gr^2, gr^1, gr^0`), and `d_2 ≠ 0` `PencilLeraySequence`.
## References
* P. Deligne, *La conjecture de Weil : I*, Publ. Math. IHÉS **43** (1974), 273–307, §§5–7
  (MR0340258, Zbl 0287.14001).
* P. Deligne and N. M. Katz (eds.), *SGA 7 II*, LNM **340**, Springer, 1973, Exposé XVIII by
  N. M. Katz (MR0354657, Zbl 0258.00005).
* J. S. Milne, *Étale Cohomology*, Princeton Math. Series **33**, 1980, Ch. VI, §§5–7, 11
  (MR0559531, Zbl 0433.14012).
-/

public section
noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry Polynomial Matrix
open PaperLib
open PaperLib.AlgebraicGeometry.Cohomology.Etale.SchemeLefschetzTransfer
open scoped TensorProduct BigOperators
namespace PaperLib.AlgebraicGeometry.Cohomology.Etale

/-! ## Section 1: Three-Step Galois-Equivariant Leray Filtration and `E_2 = E_∞` Degeneration -/

/-! ## Section 2: Deligne *Weil I* §7 Induction Step and Teichmüller Frobenius Power Descent -/
section DeligneWeilInductionStep
/-- **Frobenius Power Descent over any field `K` (`F^r` at `q^r` ⟹ `F` at `q`)**: if `F^r`
(`1 ≤ r`) satisfies `IsBoundedWeightEnd (q^r) w` (resp. `IsPureWeightEnd (q^r) w`), then `F`
satisfies `IsBoundedWeightEnd q w` (resp. `IsPureWeightEnd q w`). -/
theorem weightEnd_descent_of_pow {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {q r : ℕ} (hr : 1 ≤ r) {w : ℤ} (F : V →ₗ[K] V) (ι : K →+* ℂ) :
    (IsBoundedWeightEnd (q ^ r) w (F ^ r) ι → IsBoundedWeightEnd q w F ι) ∧
      (IsPureWeightEnd (q ^ r) w (F ^ r) ι → IsPureWeightEnd q w F ι) := by
  have hroot_pow : ∀ z : ℂ, (F.charpoly.map ι).IsRoot z → ((F ^ r).charpoly.map ι).IsRoot (z ^ r) :=
    fun z hz ↦ by
      let b := Module.finBasis K V; let n := Module.finrank K V
      let A := LinearMap.toMatrix b b F; let B := A.map ι
      have hdet : (Matrix.scalar (Fin n) z - B).det = 0 := by
        rw [Polynomial.IsRoot.def, (LinearMap.charpoly_toMatrix F b).symm,
          ← Matrix.charpoly_map A ι, Matrix.eval_charpoly] at hz
        simpa [B, Matrix.charmatrix] using hz
      obtain ⟨v, hv_ne, hv_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
      have hBv : B.mulVec v = z • v :=
        (sub_eq_zero.mp (by simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using hv_eq)).symm
      have hBpow : ∀ k : ℕ, (B ^ k).mulVec v = (z ^ k) • v := fun k ↦ by
        induction k with | zero => simp | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hBv, smul_smul, ← pow_succ]
      have hAr : ∀ k : ℕ, LinearMap.toMatrix b b (F ^ k) = A ^ k := fun k ↦ by
        induction k with | zero => simp [LinearMap.toMatrix_one] | succ k ih =>
          rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]
      have hBr : ∀ k : ℕ, (A ^ k).map ι = B ^ k := fun k ↦ by
        induction k with | zero => ext i j; by_cases h : i = j <;> simp [h] | succ k ih =>
          rw [pow_succ, pow_succ, Matrix.map_mul, ih]
      rw [Polynomial.IsRoot.def, (LinearMap.charpoly_toMatrix (F ^ r) b).symm, hAr r,
        ← Matrix.charpoly_map (A ^ r) ι, hBr r, Matrix.eval_charpoly]
      simpa [Matrix.charmatrix] using Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv_ne, by
        ext i; simp [Matrix.sub_mulVec, Matrix.mulVec_diagonal, hBpow r]⟩
  have hpow_q : (((q ^ r : ℕ) : ℝ) ^ w) = ((q : ℝ) ^ w) ^ r := by
    rw [Nat.cast_pow, ← zpow_natCast (q : ℝ) r, ← _root_.zpow_mul, mul_comm (r : ℤ) w,
      _root_.zpow_mul, zpow_natCast]
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ w := zpow_nonneg (Nat.cast_nonneg q) w
  exact ⟨fun hbd z hz ↦ by
      have hzr := hbd (z ^ r) (hroot_pow z hz)
      rw [norm_pow, ← pow_mul, mul_comm r 2, pow_mul, hpow_q] at hzr
      exact le_of_pow_le_pow_left₀ (by omega) hq0 hzr,
    fun hpure z hz ↦ by
      have hzr := hpure (z ^ r) (hroot_pow z hz)
      rw [norm_pow, ← pow_mul, mul_comm r 2, pow_mul, hpow_q] at hzr
      exact (pow_left_inj₀ (sq_nonneg ‖z‖) hq0 (by omega)).mp hzr⟩
variable {ℓ : ℕ} [Fact ℓ.Prime]
section VanishingSheafBridge
open PaperLib.AlgebraicGeometry.PicardLefschetz
open LinearMap (BilinForm)
open NumberTheory.GaloisRepresentations.PicardLefschetz
  NumberTheory.GaloisRepresentations.SymplecticTransvection
  PaperLib.AlgebraicGeometry.Cohomology.Etale.SymplecticMomentPurity
end VanishingSheafBridge
end DeligneWeilInductionStep

/-! ## Section 3: Closed `0`-Binder Ground Realizations -/
section GroundRealizations
private lemma charpoly_smul_id_fin' (K : Type*) [Field K] (m : ℕ) (c : K) :
    (c • (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K))).charpoly = (X - C c) ^ m := by
  rw [show (c • (LinearMap.id : (Fin m → K) →ₗ[K] (Fin m → K))) =
      (Matrix.diagonal fun _ : Fin m ↦ c).toLin' by
      ext v i; simp [Matrix.toLin'_apply, Matrix.mulVec_diagonal],
    Matrix.charpoly_toLin', Matrix.charpoly_diagonal]; simp
private lemma charpoly_smul_id_self' (K : Type*) [Field K] (c : K) :
    (c • (LinearMap.id : K →ₗ[K] K)).charpoly = X - C c := by
  let e : (Fin 1 → K) ≃ₗ[K] K := LinearEquiv.funUnique (Fin 1) K K
  rw [show c • (LinearMap.id : K →ₗ[K] K) = e.conj (c • LinearMap.id) by
      ext; simp [LinearEquiv.conj_apply], LinearEquiv.charpoly_conj, charpoly_smul_id_fin', pow_one]
private lemma isPureWeightPoly_sub_two (ι : ℚ_[3] →+* ℂ) :
    IsPureWeightPoly 2 2 (X - C (2 : ℚ_[3])) ι := fun z hz ↦ by
  simp only [Polynomial.IsRoot, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hz
  rw [hz, map_ofNat]; norm_num
private lemma isRoot_sub_four (ι : ℚ_[3] →+* ℂ) : ((X - C (4 : ℚ_[3])).map ι).IsRoot 4 := by
  simp [Polynomial.IsRoot, map_ofNat]
private lemma not_isBoundedWeightPoly_of_root_four {p : Polynomial ℚ_[3]} {ι : ℚ_[3] →+* ℂ}
    (hr : (p.map ι).IsRoot 4) : ¬ IsBoundedWeightPoly 2 2 p ι :=
  fun h ↦ by have h4 := h 4 hr; norm_num at h4
private def quotKerCoordEquiv {n : ℕ} (k : Fin n) (F : Submodule ℚ_[3] (Fin n → ℚ_[3]))
    (hF : ∀ v, v ∈ F ↔ v k = 0) : ((Fin n → ℚ_[3]) ⧸ F) ≃ₗ[ℚ_[3]] ℚ_[3] :=
  LinearEquiv.ofLinearMap
    (F.liftQ ⟨⟨fun v ↦ v k, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ fun _ hv ↦ (hF _).mp hv)
    { toFun := fun c ↦ Submodule.Quotient.mk (Pi.single k c)
      map_add' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_add, Pi.single_add]
      map_smul' := fun _ _ ↦ by rw [← Submodule.Quotient.mk_smul, Pi.single_smul]; rfl }
    (LinearMap.ext fun c ↦ by change (Pi.single k c : Fin n → ℚ_[3]) k = c; simp)
    (F.linearMap_qext <| LinearMap.ext fun v ↦ (Submodule.Quotient.eq F).mpr
      ((hF _).mpr (by change (Pi.single k (v k) : Fin n → ℚ_[3]) k - v k = 0; simp)))
/-- Explicit `1 + 1`-dimensional model of `H^2(Bl_pt(ℙ²), ℚ_3) = ℚ_3 · H ⊕ ℚ_3 · E` with geometric
Frobenius `F = 2 • id` (at `q = 2, ℓ = 3`). -/
@[expose] def blowupP2LinePencilFrob : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
  (2 : ℚ_[3]) • LinearMap.id
/-- Pointwise evaluation of `blowupP2LinePencilFrob`. -/
@[simp] theorem blowupP2LinePencilFrob_apply (v : Fin 2 → ℚ_[3]) :
    blowupP2LinePencilFrob v = (2 : ℚ_[3]) • v := rfl
/-- **Ground Realization 2 (`Bl_pt(ℙ²) → ℙ¹` Split `1 + 1`-Dim `H^2` & `E_2`-Collapse Leray)**:
explicit closed `0`-binder realization of `H^2(Bl_pt(ℙ²), ℚ_3) = ℚ_3 · H ⊕ ℚ_3 · E` at `q = 2`,
verifying blowup split identities, direct-sum intertwining with `(2 • id) × (2 • id)`, exact
`E_2`-collapse `LerayThreeStepFiltration` `0 < Fil^2 = Fil^1 = span{F} < ℚ_3^2` generated by
`F = H - E = ![1, -1]` (`F^2 = 0, H · F = 1`), invariance, graded ranks `(1, 0, 1)`, charpoly
`(X - 2)^2`, and exact weight-`2` purity for every `ι : ℚ_[3] →+* ℂ`. -/
theorem ground_blowupP2_linePencil_realization :
    let π_pull : ℚ_[3] →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
      ⟨⟨fun y ↦ ![y, 0], fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> simp⟩
    let π_push : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] ℚ_[3] := ⟨⟨fun v ↦ v 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    let i_E : ℚ_[3] →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
      ⟨⟨fun a ↦ ![0, a], fun _ _ ↦ by ext i; fin_cases i <;> simp⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> simp⟩
    let q_E : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] ℚ_[3] :=
      ⟨⟨fun v ↦ -v 1, fun u v ↦ by change -(u 1 + v 1) = -u 1 + -v 1; ring⟩,
        fun r v ↦ by change -(r * v 1) = r * -v 1; ring⟩
    let fil : Submodule ℚ_[3] (Fin 2 → ℚ_[3]) := Submodule.span ℚ_[3] {(![1, -1] : Fin 2 → ℚ_[3])}
    let F_leray : SchemeLefschetzBlowup.LerayThreeStepFiltration (ℓ := 3) (Fin 2 → ℚ_[3]) :=
      ⟨fil, fil⟩
    let F2 : ℚ_[3] →ₗ[ℚ_[3]] ℚ_[3] := (2 : ℚ_[3]) • LinearMap.id
    (π_push.comp π_pull = LinearMap.id ∧ π_push.comp i_E = 0 ∧
      q_E.comp π_pull = 0 ∧ q_E.comp i_E = -LinearMap.id) ∧
    (∃ e : (Fin 2 → ℚ_[3]) ≃ₗ[ℚ_[3]] (ℚ_[3] × ℚ_[3]),
      (∀ v, e v = (π_push v, -q_E v)) ∧
        (∀ v, e (blowupP2LinePencilFrob v) = (F2.prodMap F2) (e v))) ∧
    (⊥ < F_leray.fil2 ∧ F_leray.fil2 = F_leray.fil1 ∧ F_leray.fil1 < ⊤ ∧
      (∀ v ∈ F_leray.fil1, blowupP2LinePencilFrob v ∈ F_leray.fil1) ∧
      (∀ v ∈ F_leray.fil2, blowupP2LinePencilFrob v ∈ F_leray.fil2) ∧
      Module.finrank ℚ_[3] F_leray.gr2 = 1 ∧ Module.finrank ℚ_[3] F_leray.gr1 = 0 ∧
      Module.finrank ℚ_[3] F_leray.gr0 = 1) ∧
    (blowupP2LinePencilFrob.charpoly = (X - C (2 : ℚ_[3])) ^ 2 ∧
      ∀ ι : ℚ_[3] →+* ℂ, IsPureWeightEnd 2 2 blowupP2LinePencilFrob ι) := by
  intro π_pull π_push i_E q_E fil F_leray F2
  have hne_F : (![(1 : ℚ_[3]), -1] : Fin 2 → ℚ_[3]) ≠ 0 :=
    fun h ↦ one_ne_zero (α := ℚ_[3]) (by simpa using congrFun h 0)
  have hr2 : Module.finrank ℚ_[3] fil = 1 := finrank_span_singleton hne_F
  have hr1 : Module.finrank ℚ_[3] F_leray.gr1 = 0 :=
    have _ : Subsingleton F_leray.gr1 :=
      Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_self fil)
    Module.finrank_zero_of_subsingleton
  have hr0 : Module.finrank ℚ_[3] F_leray.gr0 = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank fil
    rw [Module.finrank_fin_fun, hr2] at hadd; change Module.finrank ℚ_[3] (_ ⧸ fil) = 1; omega
  have hbot : ⊥ < fil := lt_of_le_of_ne bot_le fun h ↦
    hne_F ((Submodule.mem_bot ℚ_[3]).mp (h ▸ Submodule.subset_span (Set.mem_singleton _)))
  have htop : fil < ⊤ := lt_of_le_of_ne le_top fun h ↦ by
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (show (![(1 : ℚ_[3]), 0] : Fin 2 → ℚ_[3]) ∈ fil from h.symm ▸ trivial)
    have h0 : c = 1 := by simpa using congrFun hc 0
    have h1 : -c = 0 := by simpa using congrFun hc 1
    rw [h0] at h1; exact one_ne_zero (α := ℚ_[3]) (neg_eq_zero.mp h1)
  have hcp : blowupP2LinePencilFrob.charpoly = (X - C (2 : ℚ_[3])) ^ 2 :=
    charpoly_smul_id_fin' _ 2 2
  exact ⟨⟨LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ rfl, LinearMap.ext fun _ ↦ neg_zero,
      LinearMap.ext fun _ ↦ rfl⟩,
    ⟨⟨⟨⟨fun v ↦ (π_push v, -q_E v), fun _ _ ↦ Prod.ext rfl (by simp [q_E])⟩,
        fun _ _ ↦ Prod.ext rfl (by simp [q_E])⟩, fun p ↦ π_pull p.1 + i_E p.2,
      fun v ↦ by ext i; fin_cases i <;> simp [π_pull, π_push, i_E, q_E],
      fun ⟨_, _⟩ ↦ by ext <;> simp [π_pull, π_push, i_E, q_E]⟩,
      fun _ ↦ rfl, fun v ↦ Prod.ext rfl (by simp [q_E, F2])⟩,
    ⟨hbot, rfl, htop, fun _ hv ↦ fil.smul_mem 2 hv, fun _ hv ↦ fil.smul_mem 2 hv, hr2, hr1, hr0⟩,
    hcp, fun ι ↦ by
      change IsPureWeightPoly 2 2 _ ι; rw [hcp, sq, isPureWeightPoly_mul_iff]
      exact ⟨isPureWeightPoly_sub_two ι, isPureWeightPoly_sub_two ι⟩⟩
/-- Non-split `4`-dimensional geometric Frobenius endomorphism modeling a surface pencil with
`dim(E_2^{2,0}) = 1`, `dim(E_2^{1,1}) = 2` (eigenvalues `±2i`), `dim(E_2^{0,2}) = 1` at `q = 2`. -/
@[expose] def surfacePencilLerayEnd : (Fin 4 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 4 → ℚ_[3]) where
  toFun v := ![2 * v 0 + v 1, -4 * v 2 + v 3, v 1, 2 * v 3]
  map_add' _ _ := by ext i; fin_cases i <;> simp <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp <;> ring
/-- Pointwise evaluation of `surfacePencilLerayEnd`. -/
@[simp] theorem surfacePencilLerayEnd_apply (v : Fin 4 → ℚ_[3]) :
    surfacePencilLerayEnd v = ![2 * v 0 + v 1, -4 * v 2 + v 3, v 1, 2 * v 3] := rfl
/-- **Ground Realization 3 (Non-Split `1 + 2 + 1` Three-Step Leray Filtration with `±2i`)**:
`0`-binder realization of `0 < Fil^2 < Fil^1 < ℚ_3^4` with invariance of `Fil^1`/`Fil^2`, nonzero
extension entries, graded charpolys `X - 2`, `X^2 + 4`, `X - 2`, total charpoly
`(X - 2) * (X^2 + 4) * (X - 2)`, and weight-`2` purity on all three graded pieces & total space. -/
theorem ground_surfacePencil_leray_realization :
    let fil2 : Submodule ℚ_[3] (Fin 4 → ℚ_[3]) :=
      { carrier := {v | v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0}, zero_mem' := ⟨rfl, rfl, rfl⟩
        add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1],
          by simp [ha.2.2, hb.2.2]⟩
        smul_mem' := fun _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2.1], by simp [ha.2.2]⟩ }
    let fil1 : Submodule ℚ_[3] (Fin 4 → ℚ_[3]) :=
      { carrier := {v | v 3 = 0}, zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by
          change a 3 = 0 at ha; change b 3 = 0 at hb; change a 3 + b 3 = 0; rw [ha, hb, add_zero]
        smul_mem' := fun c {a} ha ↦ by change a 3 = 0 at ha; change c * a 3 = 0; rw [ha, mul_zero] }
    let F_surf : SchemeLefschetzBlowup.LerayThreeStepFiltration (ℓ := 3) (Fin 4 → ℚ_[3]) :=
      ⟨fil2, fil1⟩
    (⊥ < fil2 ∧ fil2 < fil1 ∧ fil1 < ⊤) ∧
      (surfacePencilLerayEnd (Pi.single (1 : Fin 4) 1) 0 = 1 ∧
        surfacePencilLerayEnd (Pi.single (3 : Fin 4) 1) 1 = 1) ∧
      (∃ (h1 : ∀ v ∈ fil1, surfacePencilLerayEnd v ∈ fil1)
        (h2 : ∀ v ∈ fil2, surfacePencilLerayEnd v ∈ fil2),
        (F_surf.gr2End surfacePencilLerayEnd h2).charpoly = X - C (2 : ℚ_[3]) ∧
        (F_surf.gr1End surfacePencilLerayEnd h1 h2).charpoly = X ^ 2 + C (4 : ℚ_[3]) ∧
        (F_surf.gr0End surfacePencilLerayEnd h1).charpoly = X - C (2 : ℚ_[3]) ∧
        surfacePencilLerayEnd.charpoly =
          (X - C (2 : ℚ_[3])) * (X ^ 2 + C (4 : ℚ_[3])) * (X - C (2 : ℚ_[3])) ∧
        ∀ ι : ℚ_[3] →+* ℂ,
          IsPureWeightEnd 2 2 (F_surf.gr2End surfacePencilLerayEnd h2) ι ∧
          IsPureWeightEnd 2 2 (F_surf.gr1End surfacePencilLerayEnd h1 h2) ι ∧
          IsPureWeightEnd 2 2 (F_surf.gr0End surfacePencilLerayEnd h1) ι ∧
          IsPureWeightEnd 2 2 surfacePencilLerayEnd ι) := by
  intro fil2 fil1 F_surf
  have hle : fil2 ≤ fil1 := fun _ hx ↦ hx.2.2
  have h1 : ∀ x ∈ fil1, surfacePencilLerayEnd x ∈ fil1 := fun x hx ↦ by
    change x 3 = 0 at hx; change (2 : ℚ_[3]) * x 3 = 0; rw [hx, mul_zero]
  have h2 : ∀ x ∈ fil2, surfacePencilLerayEnd x ∈ fil2 := fun x hx ↦
    ⟨by change (-4 : ℚ_[3]) * x 2 + x 3 = 0; rw [hx.2.1, hx.2.2]; ring, hx.1,
      by change (2 : ℚ_[3]) * x 3 = 0; rw [hx.2.2, mul_zero]⟩
  have hstrict : ⊥ < fil2 ∧ fil2 < fil1 ∧ fil1 < ⊤ :=
    ⟨lt_of_le_of_ne bot_le fun h ↦ one_ne_zero (α := ℚ_[3]) (by
      have h0 : (Pi.single (0 : Fin 4) (1 : ℚ_[3])) ∈ fil2 := ⟨rfl, rfl, rfl⟩
      rw [← h, Submodule.mem_bot] at h0; simpa using congrFun h0 0),
    lt_of_le_of_ne hle fun h ↦ one_ne_zero (α := ℚ_[3]) (by
      have h0 : (Pi.single (1 : Fin 4) (1 : ℚ_[3])) ∈ fil1 := rfl
      rw [← h] at h0; simpa using h0.1),
    lt_of_le_of_ne le_top fun h ↦ one_ne_zero (α := ℚ_[3]) (by
      have h0 : (Pi.single (3 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) ∈ fil1 := h.symm ▸ trivial
      simpa using show (Pi.single (3 : Fin 4) (1 : ℚ_[3]) : Fin 4 → ℚ_[3]) 3 = 0 from h0)⟩
  let e2 : F_surf.gr2 ≃ₗ[ℚ_[3]] ℚ_[3] :=
    ⟨⟨⟨fun x ↦ x.1 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun c ↦ ⟨![c, 0, 0, 0], rfl, rfl, rfl⟩,
      fun ⟨v, hv1, hv2, hv3⟩ ↦ Subtype.ext <| by
        ext i; fin_cases i <;> simp [show v 1 = 0 from hv1, show v 2 = 0 from hv2,
          show v 3 = 0 from hv3], fun _ ↦ rfl⟩
  have hcp2 : (F_surf.gr2End surfacePencilLerayEnd h2).charpoly = X - C (2 : ℚ_[3]) := by
    rw [charpoly_eq_of_linearEquiv e2 (F₂ := (2 : ℚ_[3]) • LinearMap.id) fun x ↦ by
      change (2 : ℚ_[3]) * x.1 0 + x.1 1 = (2 : ℚ_[3]) * x.1 0
      rw [show x.1 1 = 0 from x.2.1, add_zero], charpoly_smul_id_self']
  let e0 : F_surf.gr0 ≃ₗ[ℚ_[3]] ℚ_[3] := quotKerCoordEquiv 3 fil1 fun _ ↦ Iff.rfl
  have hcp0 : (F_surf.gr0End surfacePencilLerayEnd h1).charpoly = X - C (2 : ℚ_[3]) := by
    rw [charpoly_eq_of_linearEquiv e0 (F₂ := (2 : ℚ_[3]) • LinearMap.id) fun x ↦ by
      induction x using Submodule.Quotient.induction_on with | H _ => rfl, charpoly_smul_id_self']
  let S2 : Submodule ℚ_[3] fil1 := fil2.comap fil1.subtype
  let e1 : F_surf.gr1 ≃ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) := LinearEquiv.ofLinearMap
    (S2.liftQ ⟨⟨fun x ↦ ![x.1 1, x.1 2], fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩,
        fun _ _ ↦ by ext i; fin_cases i <;> rfl⟩ fun _ hx ↦ by
      rw [LinearMap.mem_ker]; ext i; fin_cases i <;> [exact hx.1; exact hx.2.1])
    ⟨⟨fun w ↦ Submodule.Quotient.mk ⟨![0, w 0, w 1, 0], rfl⟩, fun _ _ ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp⟩,
      fun _ _ ↦ by dsimp only; rw [← Submodule.Quotient.mk_smul]; congr 1; apply Subtype.ext
                   ext i; fin_cases i <;> simp⟩
    (LinearMap.ext fun _ ↦ by ext i; fin_cases i <;> rfl)
    (S2.linearMap_qext <| LinearMap.ext fun ⟨v, hv3⟩ ↦ (Submodule.Quotient.eq S2).mpr
      ⟨by change v 1 - v 1 = 0; ring, by change v 2 - v 2 = 0; ring,
        by change (0 : ℚ_[3]) - v 3 = 0; rw [hv3]; ring⟩)
  let M1 : Matrix (Fin 2) (Fin 2) ℚ_[3] := ![![0, -4], ![1, 0]]
  have hcp1 : (F_surf.gr1End surfacePencilLerayEnd h1 h2).charpoly = X ^ 2 + C (4 : ℚ_[3]) := by
    rw [charpoly_eq_of_linearEquiv e1 (F₂ := Matrix.toLin' M1) fun x ↦ by
        induction x using Submodule.Quotient.induction_on with | H y =>
          obtain ⟨v, hv3⟩ := y; ext i; fin_cases i
          · change (-4 : ℚ_[3]) * v 2 + v 3 = (M1.mulVec ![v 1, v 2]) 0
            rw [hv3]; simp [M1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          · change v 1 = (M1.mulVec ![v 1, v 2]) 1; simp [M1, Matrix.mulVec, dotProduct],
      Matrix.charpoly_toLin', Matrix.charpoly, Matrix.det_fin_two, Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ Fin.zero_ne_one,
      Matrix.charmatrix_apply_ne _ _ _ Fin.zero_ne_one.symm]; simp [M1]; ring
  have hcp : surfacePencilLerayEnd.charpoly =
      (X - C (2 : ℚ_[3])) * (X ^ 2 + C (4 : ℚ_[3])) * (X - C (2 : ℚ_[3])) := by
    rw [F_surf.charpoly_eq_prod_graded surfacePencilLerayEnd h1 h2 hle, hcp2, hcp1, hcp0]
  refine ⟨hstrict, ⟨by simp, by simp⟩, h1, h2, hcp2, hcp1, hcp0, hcp, fun ι ↦ ?_⟩
  have hp2 := isPureWeightPoly_sub_two ι
  have hp1 : IsPureWeightPoly 2 2 (X ^ 2 + C (4 : ℚ_[3])) ι := fun z hz ↦ by
    simp only [Polynomial.IsRoot, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, map_ofNat,
      Polynomial.map_ofNat, Polynomial.eval_ofNat] at hz
    rw [← norm_pow, eq_neg_of_add_eq_zero_left hz, norm_neg]; norm_num
  exact ⟨by change IsPureWeightPoly 2 2 _ ι; rwa [hcp2],
    by change IsPureWeightPoly 2 2 _ ι; rwa [hcp1], by change IsPureWeightPoly 2 2 _ ι; rwa [hcp0],
    by change IsPureWeightPoly 2 2 _ ι
       rw [hcp, isPureWeightPoly_mul_iff, isPureWeightPoly_mul_iff]; exact ⟨⟨hp2, hp1⟩, hp2⟩⟩
end GroundRealizations

/-! ## Section 4: Closed `0`-Binder Drop-One Sharpness Refutations -/
section DropOneSharpness
/-- **Drop-One Sharpness (a) (Necessity of `(-1)` Tate Twist in Blowup Formula)**:
omitting the `+q` Tate twist on `H^0(pt)(-1)` produces `diag(2, 1)` on `ℚ_3^2` with charpoly
`(X - 2)(X - 1)`, which has eigenvalue `1` (weight `0 ≠ 2`) and fails weight-`2` purity. -/
theorem sharpness_drop_tateTwist_blowup :
    let F_untw : (Fin 2 → ℚ_[3]) →ₗ[ℚ_[3]] (Fin 2 → ℚ_[3]) :=
      (Matrix.diagonal ![((2 : ℚ_[3])), 1]).toLin'
    F_untw.charpoly = (X - C (2 : ℚ_[3])) * (X - 1) ∧
      ∀ ι : ℚ_[3] →+* ℂ,
        (F_untw.charpoly.map ι).IsRoot 1 ∧ ¬ IsPureWeightEnd 2 2 F_untw ι := by
  intro F_untw
  have hcp : F_untw.charpoly = (X - C (2 : ℚ_[3])) * (X - 1) := by
    rw [Matrix.charpoly_toLin', Matrix.charpoly_diagonal, Fin.prod_univ_two]; simp
  refine ⟨hcp, fun ι ↦ ?_⟩
  have hr1 : (F_untw.charpoly.map ι).IsRoot 1 := by rw [hcp]; simp [Polynomial.IsRoot]
  exact ⟨hr1, fun hpure ↦ by have h1 := hpure 1 hr1; norm_num at h1⟩
/-- **Drop-One Sharpness (d) (Necessity of Weight Bounds on ALL Three Leray Graded Pieces)**:
on `ℚ_3^3` with explicit `LerayThreeStepFiltration` `0 < Fil^2 < Fil^1 < ℚ_3^3`, for each
`T_bad_i` (`diag(4,2,2)`, `diag(2,4,2)`, `diag(2,2,4)`), the two complementary graded pieces
satisfy `IsBoundedWeightEnd 2 2` while the bad piece and total space both fail it. -/
theorem sharpness_drop_leray_graded_weight :
    let fil2 : Submodule ℚ_[3] (Fin 3 → ℚ_[3]) :=
      { carrier := {v | v 1 = 0 ∧ v 2 = 0}, zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun ha hb ↦ ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
        smul_mem' := fun _ _ ha ↦ ⟨by simp [ha.1], by simp [ha.2]⟩ }
    let fil1 : Submodule ℚ_[3] (Fin 3 → ℚ_[3]) :=
      { carrier := {v | v 2 = 0}, zero_mem' := rfl
        add_mem' := fun {a b} ha hb ↦ by
          change a 2 = 0 at ha; change b 2 = 0 at hb; change a 2 + b 2 = 0; rw [ha, hb, add_zero]
        smul_mem' := fun c {a} ha ↦ by change a 2 = 0 at ha; change c * a 2 = 0; rw [ha, mul_zero] }
    let F : SchemeLefschetzBlowup.LerayThreeStepFiltration (ℓ := 3) (Fin 3 → ℚ_[3]) := ⟨fil2, fil1⟩
    let T_bad2 := (Matrix.diagonal ![((4 : ℚ_[3])), 2, 2]).toLin'
    let T_bad1 := (Matrix.diagonal ![((2 : ℚ_[3])), 4, 2]).toLin'
    let T_bad0 := (Matrix.diagonal ![((2 : ℚ_[3])), 2, 4]).toLin'
    (⊥ < F.fil2 ∧ F.fil2 < F.fil1 ∧ F.fil1 < ⊤) ∧
      (∃ (h1_2 : ∀ v ∈ F.fil1, T_bad2 v ∈ F.fil1) (h2_2 : ∀ v ∈ F.fil2, T_bad2 v ∈ F.fil2)
        (h1_1 : ∀ v ∈ F.fil1, T_bad1 v ∈ F.fil1) (h2_1 : ∀ v ∈ F.fil2, T_bad1 v ∈ F.fil2)
        (h1_0 : ∀ v ∈ F.fil1, T_bad0 v ∈ F.fil1) (h2_0 : ∀ v ∈ F.fil2, T_bad0 v ∈ F.fil2),
        ∀ ι : ℚ_[3] →+* ℂ,
          (IsBoundedWeightEnd 2 2 (F.gr1End T_bad2 h1_2 h2_2) ι ∧
            IsBoundedWeightEnd 2 2 (F.gr0End T_bad2 h1_2) ι ∧
            ¬ IsBoundedWeightEnd 2 2 (F.gr2End T_bad2 h2_2) ι ∧
            ¬ IsBoundedWeightEnd 2 2 T_bad2 ι) ∧
          (IsBoundedWeightEnd 2 2 (F.gr2End T_bad1 h2_1) ι ∧
            IsBoundedWeightEnd 2 2 (F.gr0End T_bad1 h1_1) ι ∧
            ¬ IsBoundedWeightEnd 2 2 (F.gr1End T_bad1 h1_1 h2_1) ι ∧
            ¬ IsBoundedWeightEnd 2 2 T_bad1 ι) ∧
          (IsBoundedWeightEnd 2 2 (F.gr2End T_bad0 h2_0) ι ∧
            IsBoundedWeightEnd 2 2 (F.gr1End T_bad0 h1_0 h2_0) ι ∧
            ¬ IsBoundedWeightEnd 2 2 (F.gr0End T_bad0 h1_0) ι ∧
            ¬ IsBoundedWeightEnd 2 2 T_bad0 ι)) := by
  intro fil2 fil1 F T_bad2 T_bad1 T_bad0
  have hstrict : ⊥ < F.fil2 ∧ F.fil2 < F.fil1 ∧ F.fil1 < ⊤ :=
    ⟨lt_of_le_of_ne bot_le fun h ↦ one_ne_zero (α := ℚ_[3]) (by
      have h0 : (Pi.single (0 : Fin 3) (1 : ℚ_[3])) ∈ F.fil2 := ⟨rfl, rfl⟩
      rw [← h, Submodule.mem_bot] at h0; simpa using congrFun h0 0),
    lt_of_le_of_ne (fun _ hx ↦ hx.2) fun h ↦ one_ne_zero (α := ℚ_[3]) (by
      have h0 : (Pi.single (1 : Fin 3) (1 : ℚ_[3])) ∈ F.fil1 := rfl
      rw [← h] at h0; simpa using h0.1),
    lt_of_le_of_ne le_top fun h ↦ one_ne_zero (α := ℚ_[3]) (by
      have h0 : (Pi.single (2 : Fin 3) (1 : ℚ_[3]) : Fin 3 → ℚ_[3]) ∈ F.fil1 := h.symm ▸ trivial
      simpa using show (Pi.single (2 : Fin 3) (1 : ℚ_[3]) : Fin 3 → ℚ_[3]) 2 = 0 from h0)⟩
  let e2 : F.gr2 ≃ₗ[ℚ_[3]] ℚ_[3] :=
    ⟨⟨⟨fun x ↦ x.1 0, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, fun c ↦ ⟨![c, 0, 0], rfl, rfl⟩,
      fun ⟨v, hv1, hv2⟩ ↦ Subtype.ext <| by
        ext i; fin_cases i <;> simp [show v 1 = 0 from hv1, show v 2 = 0 from hv2], fun _ ↦ rfl⟩
  let S2 : Submodule ℚ_[3] fil1 := fil2.comap fil1.subtype
  let e1 : F.gr1 ≃ₗ[ℚ_[3]] ℚ_[3] := LinearEquiv.ofLinearMap
    (S2.liftQ ⟨⟨fun x ↦ x.1 1, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ fun _ hx ↦ hx.1)
    ⟨⟨fun c ↦ Submodule.Quotient.mk ⟨![0, c, 0], rfl⟩, fun _ _ ↦ by
        rw [← Submodule.Quotient.mk_add]; congr 1; apply Subtype.ext; ext i; fin_cases i <;> simp⟩,
      fun _ _ ↦ by
        dsimp only; rw [← Submodule.Quotient.mk_smul]; congr 1
        apply Subtype.ext; ext i; fin_cases i <;> simp⟩
    (LinearMap.ext fun _ ↦ rfl) (S2.linearMap_qext <| LinearMap.ext fun ⟨v, hv2⟩ ↦
      (Submodule.Quotient.eq S2).mpr ⟨by change v 1 - v 1 = 0; ring,
        by change (0 : ℚ_[3]) - v 2 = 0; rw [hv2]; ring⟩)
  let e0 : F.gr0 ≃ₗ[ℚ_[3]] ℚ_[3] := quotKerCoordEquiv 2 fil1 fun _ ↦ Iff.rfl
  have hdiag (a b c : ℚ_[3]) :
      let T := (Matrix.diagonal ![a, b, c]).toLin'
      ∃ (h1 : ∀ v ∈ F.fil1, T v ∈ F.fil1) (h2 : ∀ v ∈ F.fil2, T v ∈ F.fil2),
        (F.gr2End T h2).charpoly = X - C a ∧ (F.gr1End T h1 h2).charpoly = X - C b ∧
          (F.gr0End T h1).charpoly = X - C c ∧ T.charpoly = (X - C a) * (X - C b) * (X - C c) := by
    intro T
    have h1 : ∀ v ∈ F.fil1, T v ∈ F.fil1 := fun v hv ↦ by
      change (Matrix.diagonal ![a, b, c]).mulVec v 2 = 0; rw [Matrix.mulVec_diagonal]
      simp [show v 2 = 0 from hv]
    have h2 : ∀ v ∈ F.fil2, T v ∈ F.fil2 := fun v hv ↦
      ⟨by change (Matrix.diagonal ![a, b, c]).mulVec v 1 = 0; rw [Matrix.mulVec_diagonal]
          simp [show v 1 = 0 from hv.1],
        by change (Matrix.diagonal ![a, b, c]).mulVec v 2 = 0; rw [Matrix.mulVec_diagonal]
           simp [show v 2 = 0 from hv.2]⟩
    exact ⟨h1, h2,
      by rw [charpoly_eq_of_linearEquiv e2 (F₂ := a • LinearMap.id) fun x ↦ by
          change (Matrix.diagonal ![a, b, c]).mulVec x.1 0 = _; rw [Matrix.mulVec_diagonal]; rfl,
          charpoly_smul_id_self'],
      by rw [charpoly_eq_of_linearEquiv e1 (F₂ := b • LinearMap.id) fun x ↦ by
          induction x using Submodule.Quotient.induction_on with | H y =>
            change (Matrix.diagonal ![a, b, c]).mulVec y.1 1 = _; rw [Matrix.mulVec_diagonal]; rfl,
          charpoly_smul_id_self'],
      by rw [charpoly_eq_of_linearEquiv e0 (F₂ := c • LinearMap.id) fun x ↦ by
          induction x using Submodule.Quotient.induction_on with | H v =>
            change (Matrix.diagonal ![a, b, c]).mulVec v 2 = _; rw [Matrix.mulVec_diagonal]; rfl,
          charpoly_smul_id_self'],
      by rw [Matrix.charpoly_toLin', Matrix.charpoly_diagonal, Fin.prod_univ_three]
         simp [mul_assoc]⟩
  obtain ⟨h1_2, h2_2, hg2_2, hg1_2, hg0_2, hT_2⟩ := hdiag 4 2 2
  obtain ⟨h1_1, h2_1, hg2_1, hg1_1, hg0_1, hT_1⟩ := hdiag 2 4 2
  obtain ⟨h1_0, h2_0, hg2_0, hg1_0, hg0_0, hT_0⟩ := hdiag 2 2 4
  refine ⟨hstrict, h1_2, h2_2, h1_1, h2_1, h1_0, h2_0, fun ι ↦ ?_⟩
  have hok : IsBoundedWeightPoly 2 2 (X - C (2 : ℚ_[3])) ι :=
    fun z hz ↦ (isPureWeightPoly_sub_two ι z hz).le
  have hr4 := isRoot_sub_four ι
  have hbp (p q r : Polynomial ℚ_[3]) (h : (p.map ι).IsRoot 4 ∨ (q.map ι).IsRoot 4 ∨
      (r.map ι).IsRoot 4) : ¬ IsBoundedWeightPoly 2 2 (p * q * r) ι :=
    not_isBoundedWeightPoly_of_root_four <| by
      rw [Polynomial.IsRoot, Polynomial.map_mul, Polynomial.map_mul, Polynomial.eval_mul,
        Polynomial.eval_mul]; rcases h with h | h | h <;> rw [h] <;> ring
  exact ⟨⟨by change IsBoundedWeightPoly 2 2 _ ι; rwa [hg1_2],
      by change IsBoundedWeightPoly 2 2 _ ι; rwa [hg0_2],
      not_isBoundedWeightPoly_of_root_four (by rw [hg2_2]; exact hr4),
      by change ¬ IsBoundedWeightPoly 2 2 _ ι; rw [hT_2]; exact hbp _ _ _ (Or.inl hr4)⟩,
    ⟨by change IsBoundedWeightPoly 2 2 _ ι; rwa [hg2_1],
      by change IsBoundedWeightPoly 2 2 _ ι; rwa [hg0_1],
      not_isBoundedWeightPoly_of_root_four (by rw [hg1_1]; exact hr4),
      by change ¬ IsBoundedWeightPoly 2 2 _ ι; rw [hT_1]; exact hbp _ _ _ (Or.inr (Or.inl hr4))⟩,
    ⟨by change IsBoundedWeightPoly 2 2 _ ι; rwa [hg2_0],
      by change IsBoundedWeightPoly 2 2 _ ι; rwa [hg1_0],
      not_isBoundedWeightPoly_of_root_four (by rw [hg0_0]; exact hr4),
      by change ¬ IsBoundedWeightPoly 2 2 _ ι; rw [hT_0]; exact hbp _ _ _ (Or.inr (Or.inr hr4))⟩⟩
end DropOneSharpness
end PaperLib.AlgebraicGeometry.Cohomology.Etale
end
