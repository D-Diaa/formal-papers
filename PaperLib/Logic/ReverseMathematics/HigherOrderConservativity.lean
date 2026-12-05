module

public import PaperLib.Logic.ReverseMathematics.ContinuityModel
public import PaperLib.Logic.ReverseMathematics.Sigma1Separation

import PaperLib.Logic.ReverseMathematics.ContinuousAssociatePrinciples
import PaperLib.Logic.ReverseMathematics.KleeneHEOModel

/-!
# Higher-Order Conservativity over $\mathsf{WKL}_0$ and Consistency of $\mathsf{C}_{\mathrm{inj}}$

This module formalizes higher-order countability refutations together with full semantic proofs
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Kohlenbach's
$\mathcal{L}_2$-conservativity of $\mathsf{RCA}_0^\omega + (\mathsf{MUC})$ over $\mathsf{WKL}_0$
and the Normann--Sanders consistency of $\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1} +
\mathsf{C}_{\mathrm{inj}}$:
- **Countability refutations (`RangeRefutation`)**: in any `TypeStructure` modeling
  $\mathsf{RCA}_0^\omega + \mathsf{QF\text{-}AC}^{0,1}$, no functional injective on binary sequences
  has its binary range in `M.omegaModel` (`IsRCA0Omega.binSeq_range_notMem_omegaModel_of_inj`),
  refuting $\mathsf{C}_{\mathrm{bij}}$ (`IsRCA0Omega.not_modelsCBij_of_modelsQFAC01`) and refuting
  $\mathsf{C}_{\mathrm{inj}}$ under type-$2$ binary-range comprehension
  (`IsRCA0Omega.not_modelsCInj_of_sigma11Range`).
- **Base-case and sharpness witnesses (`BaseAndSharpness`)**: `kohlenbach_muc_continuous_base` via
  `TypeStructure.continuous`; `normannSanders_sharpness_full_and_sigma11` via `TypeStructure.full`
  and $\Sigma^1_1$ range comprehension; and `superExpTraceFormula`, `superExpTowerSentence`,
  `kohlenbach_sharpness_elemCut_rca0star`, and `not_kohlenbach_muc_conservative_over_rca0Star`
  showing `ModelsWKL0` cannot be weakened to `ModelsRCA0Star`.
- **Conservativity, consistency, and consequences**: `kohlenbach_muc_conservative_over_wkl0`
  (proved unconditionally via `TypeStructure.ecf`), `kohlenbach_muc_conservative_over_wkl0_all`,
  `kohlenbach_muc_conservative_over_wkl0_nat`, `normannSanders_z2Omega_models_qfac01_cInj`
  (proved unconditionally via `TypeStructure.kleeneHEO`),
  `normannSanders_z2Omega_models_qfac01_cInj_not_cBij`, and `not_z2Omega_qfac01_imp_cBij_of_cInj`.

## Main declarations

- `PaperLib.TypeStructure.IsRCA0Omega.binSeq_range_notMem_omegaModel_of_inj`,
  `PaperLib.TypeStructure.IsRCA0Omega.not_modelsCBij_of_modelsQFAC01`,
  `PaperLib.TypeStructure.IsRCA0Omega.not_modelsCInj_of_sigma11Range`.
- `PaperLib.TypeStructure.kohlenbach_muc_continuous_base`,
  `PaperLib.TypeStructure.normannSanders_sharpness_full_and_sigma11`,
  `PaperLib.TypeStructure.superExpTraceFormula`, `PaperLib.TypeStructure.superExpTowerSentence`,
  `PaperLib.TypeStructure.kohlenbach_sharpness_elemCut_rca0star`,
  `PaperLib.TypeStructure.not_kohlenbach_muc_conservative_over_rca0Star`.
- `PaperLib.TypeStructure.kohlenbach_muc_conservative_over_wkl0`,
  `PaperLib.TypeStructure.normannSanders_z2Omega_models_qfac01_cInj`,
  `PaperLib.TypeStructure.kohlenbach_muc_conservative_over_wkl0_all`,
  `PaperLib.TypeStructure.kohlenbach_muc_conservative_over_wkl0_nat`,
  `PaperLib.TypeStructure.normannSanders_z2Omega_models_qfac01_cInj_not_cBij`,
  `PaperLib.TypeStructure.not_z2Omega_qfac01_imp_cBij_of_cInj`.

## References

- U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics 2001* (Lect. Notes
  Log. 21), Assoc. Symbol. Logic, 2005, pp. 281--295, Proposition 3.15.
- D. Normann and S. Sanders, *On the uncountability of $\mathbb{R}$*, J. Symbolic Logic 87
  (2022), no. 4, 1474--1521, Theorem 3.26.
-/

public section

section
open TypeStructure
open scoped SimpleType

namespace PaperLib.TypeStructure

/-! ### 1. Binary-Range Refutation of $\mathsf{C}_{\mathrm{bij}}$ and $\mathsf{C}_{\mathrm{inj}}$ -/

section RangeRefutation

private lemma eq_zero_of_le_one_of_ne_one {M₀ : Type*} [ExpArith M₀] {a : M₀}
    (ha : a ≤ 1) (hne : a ≠ 1) : a = 0 := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with h0 | hpos
  · exact h0.symm
  · exact absurd (le_antisymm ha (by simpa using ExpArith.add_one_le_iff.mpr hpos)) hne

private noncomputable def combK {M : TypeStructure} (hC : M.HasCombinators) (σ τ : SimpleType) :
    M.carrier (σ ⇒ τ ⇒ σ) := Classical.choose (hC.1 σ τ)

private lemma app_combK {M : TypeStructure} (hC : M.HasCombinators) {σ τ : SimpleType}
    (x : M.carrier σ) (y : M.carrier τ) :
    M.app (M.app (combK hC σ τ) x) y = x := Classical.choose_spec (hC.1 σ τ) x y

private noncomputable def combS {M : TypeStructure} (hC : M.HasCombinators) (σ τ ρ : SimpleType) :
    M.carrier ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) := Classical.choose (hC.2 σ τ ρ)

private lemma app_combS {M : TypeStructure} (hC : M.HasCombinators) {σ τ ρ : SimpleType}
    (x : M.carrier (σ ⇒ τ ⇒ ρ)) (y : M.carrier (σ ⇒ τ)) (z : M.carrier σ) :
    M.app (M.app (M.app (combS hC σ τ ρ) x) y) z = M.app (M.app x z) (M.app y z) :=
  Classical.choose_spec (hC.2 σ τ ρ) x y z

private noncomputable def combB {M : TypeStructure} (hC : M.HasCombinators)
    (σ τ ρ : SimpleType) : M.carrier ((τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) :=
  M.app (M.app (combS hC (τ ⇒ ρ) (σ ⇒ τ ⇒ ρ) ((σ ⇒ τ) ⇒ σ ⇒ ρ))
    (M.app (combK hC ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) (τ ⇒ ρ)) (combS hC σ τ ρ)))
    (combK hC (τ ⇒ ρ) σ)

private lemma app_combB {M : TypeStructure} (hC : M.HasCombinators) {σ τ ρ : SimpleType}
    (g : M.carrier (τ ⇒ ρ)) (f : M.carrier (σ ⇒ τ)) (x : M.carrier σ) :
    M.app (M.app (M.app (combB hC σ τ ρ) g) f) x = M.app g (M.app f x) := by
  rw [combB, app_combS, app_combK, app_combS, app_combK]

private noncomputable def opEqInd {M : TypeStructure} (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) := Classical.choose hA.2.2.2.2.2.1

private lemma eval_opEqInd_le {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opEqInd hA) (M.ofNat x)) (M.ofNat y)) ≤ 1 :=
  (Classical.choose_spec hA.2.2.2.2.2.1 x y).1

private lemma eval_opEqInd_eq_one_iff {M : TypeStructure} (hA : M.HasArithOps)
    (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opEqInd hA) (M.ofNat x)) (M.ofNat y)) = 1 ↔ x = y :=
  (Classical.choose_spec hA.2.2.2.2.2.1 x y).2

private noncomputable def opLeInd {M : TypeStructure} (hA : M.HasArithOps) :
    M.carrier (.base ⇒ .base ⇒ .base) := Classical.choose hA.2.2.2.2.2.2.1

private lemma eval_opLeInd_le {M : TypeStructure} (hA : M.HasArithOps) (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opLeInd hA) (M.ofNat x)) (M.ofNat y)) ≤ 1 :=
  (Classical.choose_spec hA.2.2.2.2.2.2.1 x y).1

private lemma eval_opLeInd_eq_one_iff {M : TypeStructure} (hA : M.HasArithOps)
    (x y : M.natCarrier) :
    M.toNat (M.app (M.app (opLeInd hA) (M.ofNat x)) (M.ofNat y)) = 1 ↔ x ≤ y :=
  (Classical.choose_spec hA.2.2.2.2.2.2.1 x y).2

private lemma leInd_one_iff_imp {M : TypeStructure} (hA : M.HasArithOps) {a b : M.natCarrier}
    (ha : a ≤ 1) (hb : b ≤ 1) :
    M.toNat (M.app (M.app (opLeInd hA) (M.ofNat a)) (M.ofNat b)) = 1 ↔ (a = 1 → b = 1) := by
  rw [eval_opLeInd_eq_one_iff]
  refine ⟨fun hle h1 ↦ le_antisymm hb (h1 ▸ hle), fun himp ↦ ?_⟩
  by_cases h1 : a = 1
  · rw [h1, himp h1]
  · rw [eq_zero_of_le_one_of_ne_one ha h1]; exact zero_le

private noncomputable def toBinOp {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) : M.carrier ((.base ⇒ .base) ⇒ .base ⇒ .base) :=
  M.app (combB hC .base .base .base) (M.app (opEqInd hA) (M.ofNat 1))

private lemma evalNat1_toBinOp {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (f : M.carrier (.base ⇒ .base)) (x : M.natCarrier) :
    M.evalNat1 (M.app (toBinOp hC hA) f) x =
      M.toNat (M.app (M.app (opEqInd hA) (M.ofNat 1)) (M.ofNat (M.evalNat1 f x))) := by
  rw [M.evalNat1_def, toBinOp, app_combB, ← M.ofNat_toNat (M.app f (M.ofNat x))]; rfl

private lemma isBinSeq_toBinOp {M : TypeStructure} (hC : M.HasCombinators) (hA : M.HasArithOps)
    (f : M.carrier (.base ⇒ .base)) : M.IsBinSeq (M.app (toBinOp hC hA) f) :=
  M.isBinSeq_iff.mpr fun x ↦ by rw [evalNat1_toBinOp]; exact eval_opEqInd_le hA 1 _

private lemma app_toBinOp_of_isBinSeq {M : TypeStructure} (hC : M.HasCombinators)
    (hA : M.HasArithOps) {f : M.carrier (.base ⇒ .base)} (hf : M.IsBinSeq f) :
    M.app (toBinOp hC hA) f = f := by
  refine M.ext_evalNat1 fun x ↦ ?_
  rw [evalNat1_toBinOp]
  by_cases h1 : M.evalNat1 f x = 1
  · rw [h1, (eval_opEqInd_eq_one_iff hA 1 1).mpr rfl]
  · rw [eq_zero_of_le_one_of_ne_one (M.isBinSeq_iff.mp hf x) h1]
    exact eq_zero_of_le_one_of_ne_one (eval_opEqInd_le hA 1 0)
      (fun h10 ↦ one_ne_zero ((eval_opEqInd_eq_one_iff hA 1 0).mp h10))

/-- In any `TypeStructure` modeling $\mathsf{RCA}_0^\omega + \mathsf{QF\text{-}AC}^{0,1}$, no
type-$2$ functional `Φ` injective on binary sequences (`IsBinSeq`) has its binary range
$\{n \mid \exists f,\; \mathrm{IsBinSeq}(f) \land \Phi(f) = n\}$ represented in `M.omegaModel`. -/
theorem IsRCA0Omega.binSeq_range_notMem_omegaModel_of_inj {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (hAC01 : M.ModelsQFAC01)
    {Φ : M.carrier ((.base ⇒ .base) ⇒ .base)}
    (hinj : ∀ f g, M.IsBinSeq f → M.IsBinSeq g → M.app Φ f = M.app Φ g → f = g) :
    {n : M.natCarrier | ∃ f, M.IsBinSeq f ∧ M.app Φ f = M.ofNat n} ∉ M.omegaModel := by
  intro hrange
  set D : Set M.natCarrier := {n : M.natCarrier | ∃ f, M.IsBinSeq f ∧ M.app Φ f = M.ofNat n}
  obtain ⟨hC, hA, -, -, -⟩ := M.isRCA0Omega_iff.mp hRCA
  obtain ⟨χ, hχ⟩ := M.mem_omegaModel_iff.mp hrange
  let eqOne : M.carrier (.base ⇒ .base) := M.app (opEqInd hA) (M.ofNat 1)
  let eqZero : M.carrier (.base ⇒ .base) := M.app (opEqInd hA) (M.ofNat 0)
  let inD : M.carrier (.base ⇒ .base) := M.app (M.app (combB hC .base .base .base) eqOne) χ
  let Φ' : M.carrier ((.base ⇒ .base) ⇒ .base) :=
    M.app (M.app (combB hC (.base ⇒ .base) (.base ⇒ .base) .base) Φ) (toBinOp hC hA)
  let bEq : M.carrier (.base ⇒ ((.base ⇒ .base) ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base) :=
    M.app (M.app (combB hC .base (.base ⇒ .base)
      (((.base ⇒ .base) ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base))
      (combB hC (.base ⇒ .base) .base .base)) (opEqInd hA)
  let eqAtΦ' : M.carrier (.base ⇒ (.base ⇒ .base) ⇒ .base) :=
    M.app (M.app (combS hC .base ((.base ⇒ .base) ⇒ .base) ((.base ⇒ .base) ⇒ .base)) bEq)
      (M.app (combK hC ((.base ⇒ .base) ⇒ .base) .base) Φ')
  let leAtInD : M.carrier (.base ⇒ .base ⇒ .base) :=
    M.app (M.app (combB hC .base .base (.base ⇒ .base)) (opLeInd hA)) inD
  let step1 : M.carrier (.base ⇒ ((.base ⇒ .base) ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base) :=
    M.app (M.app (combB hC .base (.base ⇒ .base)
      (((.base ⇒ .base) ⇒ .base) ⇒ (.base ⇒ .base) ⇒ .base))
      (combB hC (.base ⇒ .base) .base .base)) leAtInD
  let step2 : M.carrier (.base ⇒ (.base ⇒ .base) ⇒ .base) :=
    M.app (M.app (combS hC .base ((.base ⇒ .base) ⇒ .base) ((.base ⇒ .base) ⇒ .base))
      step1) eqAtΦ'
  let P : M.carrier (.base ⇒ (.base ⇒ .base) ⇒ .base) :=
    M.app (M.app (combB hC .base ((.base ⇒ .base) ⇒ .base) ((.base ⇒ .base) ⇒ .base))
      (M.app (combB hC (.base ⇒ .base) .base .base) eqZero)) step2
  have hP_iff : ∀ (n : M.natCarrier) (f : M.carrier (.base ⇒ .base)),
      M.toNat (M.app (M.app P (M.ofNat n)) f) = 0 ↔
        (n ∈ D → M.app Φ (M.app (toBinOp hC hA) f) = M.ofNat n) := fun n f ↦ by
    simp only [P, step2, step1, leAtInD, eqAtΦ', bEq, Φ', inD, eqZero, eqOne,
      app_combB, app_combS, app_combK]
    set a := M.toNat (M.app (M.app (opEqInd hA) (M.ofNat 1)) (M.app χ (M.ofNat n)))
    set b := M.toNat (M.app (M.app (opEqInd hA) (M.ofNat n))
      (M.app Φ (M.app (toBinOp hC hA) f)))
    have ha_rw : M.app χ (M.ofNat n) = M.ofNat (M.evalNat1 χ n) := (M.ofNat_toNat _).symm
    have hb_rw : M.app Φ (M.app (toBinOp hC hA) f) =
        M.ofNat (M.toNat (M.app Φ (M.app (toBinOp hC hA) f))) := (M.ofNat_toNat _).symm
    have ha_le : a ≤ 1 := by dsimp only [a]; rw [ha_rw]; exact eval_opEqInd_le hA _ _
    have ha_iff : a = 1 ↔ n ∈ D := by
      dsimp only [a]; rw [ha_rw, eval_opEqInd_eq_one_iff, eq_comm, ← hχ n]
    have hb_le : b ≤ 1 := by dsimp only [b]; rw [hb_rw]; exact eval_opEqInd_le hA _ _
    have hb_iff : b = 1 ↔ M.app Φ (M.app (toBinOp hC hA) f) = M.ofNat n := by
      dsimp only [b]; rw [hb_rw, eval_opEqInd_eq_one_iff, eq_comm, ← M.ofNat_inj, ← hb_rw]
    set c := M.toNat (M.app (M.app (opLeInd hA) (M.ofNat a)) (M.ofNat b))
    have hc_iff : c = 1 ↔ (n ∈ D → M.app Φ (M.app (toBinOp hC hA) f) = M.ofNat n) :=
      (leInd_one_iff_imp hA ha_le hb_le).trans (imp_congr ha_iff hb_iff)
    change M.toNat (M.app (M.app (opEqInd hA) (M.ofNat 0))
      (M.app (M.app (opLeInd hA) (M.app (M.app (opEqInd hA) (M.ofNat 1)) (M.app χ (M.ofNat n))))
        (M.app (M.app (opEqInd hA) (M.ofNat n)) (M.app Φ (M.app (toBinOp hC hA) f))))) = 0 ↔ _
    rw [← M.ofNat_toNat (M.app (M.app (opEqInd hA) (M.ofNat 1)) (M.app χ (M.ofNat n))),
      ← M.ofNat_toNat (M.app (M.app (opEqInd hA) (M.ofNat n))
        (M.app Φ (M.app (toBinOp hC hA) f))),
      ← M.ofNat_toNat (M.app (M.app (opLeInd hA) (M.ofNat a)) (M.ofNat b))]
    exact ⟨fun hz ↦ hc_iff.mp (by_contra fun hc1 ↦ zero_ne_one (hz.symm.trans
      ((eval_opEqInd_eq_one_iff hA 0 c).mpr
        (eq_zero_of_le_one_of_ne_one (eval_opLeInd_le hA a b) hc1).symm))), fun himp ↦
      eq_zero_of_le_one_of_ne_one (eval_opEqInd_le hA 0 c) fun h1 ↦
        zero_ne_one (((eval_opEqInd_eq_one_iff hA 0 c).mp h1).trans (hc_iff.mpr himp))⟩
  have htot : ∀ n : M.natCarrier, ∃ f : M.carrier (.base ⇒ .base),
      M.toNat (M.app (M.app P (M.ofNat n)) f) = 0 := fun n ↦ by
    classical
    by_cases hn : n ∈ D
    · obtain ⟨g, hg_bin, hg_eq⟩ := hn
      exact ⟨g, (hP_iff n g).mpr fun _ ↦ by rw [app_toBinOp_of_isBinSeq hC hA hg_bin]; exact hg_eq⟩
    · exact ⟨M.app (combK hC .base .base) (M.ofNat 0),
        (hP_iff n _).mpr fun hmem ↦ absurd hmem hn⟩
  obtain ⟨Ψ, hΨ⟩ := hAC01 P htot
  let Ψ' : M.carrier (.base ⇒ .base ⇒ .base) :=
    M.app (M.app (combB hC .base (.base ⇒ .base) (.base ⇒ .base)) (toBinOp hC hA)) Ψ
  refine hRCA.not_modelsCEnum ⟨Ψ', fun g hg ↦ ?_⟩
  let n : M.natCarrier := M.toNat (M.app Φ g)
  have hΦg : M.app Φ g = M.ofNat n := (M.ofNat_toNat (M.app Φ g)).symm
  have hΨn : M.app Φ (M.app Ψ' (M.ofNat n)) = M.app Φ g := by
    dsimp only [Ψ']
    rw [app_combB, (hP_iff n (M.app Ψ (M.ofNat n))).mp (hΨ n) ⟨g, hg, hΦg⟩, hΦg]
  exact ⟨n, hinj (M.app Ψ' (M.ofNat n)) g
    (by dsimp only [Ψ']; rw [app_combB]; exact isBinSeq_toBinOp hC hA _) hg hΨn⟩

/-- Every `TypeStructure` modeling $\mathsf{RCA}_0^\omega + \mathsf{QF\text{-}AC}^{0,1}$ refutes
the countable-bijection principle $\mathsf{C}_{\mathrm{bij}}$ on Cantor space. -/
theorem IsRCA0Omega.not_modelsCBij_of_modelsQFAC01 {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (hAC01 : M.ModelsQFAC01) : ¬ M.ModelsCBij := by
  rintro ⟨Φ, hinj, hsurj⟩
  obtain ⟨hC, -, -, -, -⟩ := M.isRCA0Omega_iff.mp hRCA
  refine IsRCA0Omega.binSeq_range_notMem_omegaModel_of_inj hRCA hAC01 hinj ?_
  refine M.mem_omegaModel_iff.mpr ⟨M.app (combK hC .base .base) (M.ofNat 1), fun n ↦ ?_⟩
  rw [M.evalNat1_def, app_combK, M.toNat_ofNat]
  exact ⟨fun _ ↦ rfl, fun _ ↦ hsurj n⟩

/-- Every `TypeStructure` modeling $\mathsf{RCA}_0^\omega + \mathsf{QF\text{-}AC}^{0,1}$ together
with binary-range comprehension for type-$2$ parameters ($\Sigma^1_1$-comprehension with type-$2$
parameters) refutes $\mathsf{C}_{\mathrm{inj}}$. -/
theorem IsRCA0Omega.not_modelsCInj_of_sigma11Range {M : TypeStructure}
    (hRCA : M.IsRCA0Omega) (hAC01 : M.ModelsQFAC01)
    (hRange : ∀ Φ : M.carrier ((.base ⇒ .base) ⇒ .base),
      {n : M.natCarrier | ∃ f, M.IsBinSeq f ∧ M.app Φ f = M.ofNat n} ∈ M.omegaModel) :
    ¬ M.ModelsCInj := by
  rintro ⟨Φ, hinj⟩
  exact IsRCA0Omega.binSeq_range_notMem_omegaModel_of_inj hRCA hAC01 hinj (hRange Φ)

end RangeRefutation

/-! ### 2. Base-Case and Hypothesis-Sharpness Witnesses under standard Lean axioms -/

section BaseAndSharpness

/-- Base-case and joint-consistency witness under standard Lean axioms for Kohlenbach's
conservativity theorem: `TypeStructure.continuous` models $\mathsf{RCA}_0^\omega + (\mathsf{MUC})$,
$(\mathbb{N}, \mathcal{P}(\mathbb{N}))$ models $\mathsf{WKL}_0$, and every closed
`L2FullFormula 0 0` sentence holding across all `TypeStructure` models of
$\mathsf{RCA}_0^\omega + (\mathsf{MUC})$ holds in $(\mathbb{N}, \mathcal{P}(\mathbb{N}))$. -/
theorem kohlenbach_muc_continuous_base :
    continuous.IsRCA0Omega ∧ continuous.ModelsMUC ∧ ModelsWKL0 ℕ Set.univ ∧
    ∀ φ : L2FullFormula 0 0,
      (∀ M : TypeStructure, M.IsRCA0Omega → M.ModelsMUC →
        φ.Holds M.omegaModel Fin.elim0 Fin.elim0) →
      φ.Holds (Set.univ : Set (Set ℕ)) Fin.elim0 Fin.elim0 := by
  refine ⟨continuous_isRCA0Omega, continuous_modelsMUC, modelsWKL0_nat_univ, fun φ hφ ↦ ?_⟩
  have hc := hφ continuous continuous_isRCA0Omega continuous_modelsMUC
  rwa [continuous_omegaModel] at hc

/-- Hypothesis-sharpness witnesses under standard Lean axioms for the Normann--Sanders
consistency theorem: `TypeStructure.full` models $\mathsf{Z}_2^\omega +
\mathsf{QF\text{-}AC}^{0,1}$ yet refutes $\mathsf{C}_{\mathrm{inj}}$, and strengthening
$\mathsf{Z}_2^\omega$ to $\Sigma^1_1$ range comprehension with type-$2$ parameters refutes
$\mathsf{C}_{\mathrm{inj}}$ even over $\mathsf{RCA}_0^\omega + \mathsf{QF\text{-}AC}^{0,1}$. -/
theorem normannSanders_sharpness_full_and_sigma11 :
    (full.IsZ2Omega ∧ full.ModelsQFAC01 ∧ ¬ full.ModelsCInj) ∧
    ∀ M : TypeStructure, M.IsRCA0Omega → M.ModelsQFAC01 →
      (∀ Φ : M.carrier ((.base ⇒ .base) ⇒ .base),
        {n : M.natCarrier | ∃ f, M.IsBinSeq f ∧ M.app Φ f = M.ofNat n} ∈ M.omegaModel) →
      ¬ M.ModelsCInj :=
  ⟨⟨isZ2Omega_full, modelsQFAC01_full, not_modelsCInj_full⟩,
   fun _ hRCA hAC01 hRange ↦ IsRCA0Omega.not_modelsCInj_of_sigma11Range hRCA hAC01 hRange⟩

/-- Parameter-free $\Sigma^0_0$ formula (`L2Formula 2 0`) asserting that bit-width `K` admits a
sequence code `c < 2 ^ (K * (N + 1))` tracing the superexponential base-$2$ tower up to `N`. -/
@[expose] def superExpTraceFormula : L2Formula 2 0 :=
  L2Formula.bdExLt (.exp2 (.mul (.var 1) (.add (.var 0) .one)))
    (.and (ExpArith.seqAtEqFormula (.var 1) (.var 2) .zero .one)
      (L2Formula.bdAllLt (.var 0)
        (L2Formula.bdExLt (.exp2 (.var 1))
          (.and (ExpArith.seqAtEqFormula (.var 1) (.var 2) (.var 3) (.var 4))
            (ExpArith.seqAtEqFormula (.var 1) (.var 2) (.add (.var 3) .one)
              (.exp2 (.var 4)))))))

/-- Definitional unfolding of `superExpTraceFormula`. -/
theorem superExpTraceFormula_def :
    superExpTraceFormula =
      L2Formula.bdExLt (.exp2 (.mul (.var 1) (.add (.var 0) .one)))
        (.and (ExpArith.seqAtEqFormula (.var 1) (.var 2) .zero .one)
          (L2Formula.bdAllLt (.var 0)
            (L2Formula.bdExLt (.exp2 (.var 1))
              (.and (ExpArith.seqAtEqFormula (.var 1) (.var 2) (.var 3) (.var 4))
                (ExpArith.seqAtEqFormula (.var 1) (.var 2) (.add (.var 3) .one)
                  (.exp2 (.var 4))))))) := rfl

/-- Closed second-order sentence (`L2FullFormula 0 0`) asserting totality of finite computation
traces for the superexponential base-$2$ tower $0 \mapsto 1$, $i + 1 \mapsto 2^{x_i}$. -/
@[expose] def superExpTowerSentence : L2FullFormula 0 0 :=
  (L2Formula.all superExpTraceFormula.ex).toFull

/-- Definitional unfolding of `superExpTowerSentence`. -/
theorem superExpTowerSentence_def :
    superExpTowerSentence = (L2Formula.all superExpTraceFormula.ex).toFull := rfl

private lemma isSigma0_superExpTraceFormula : superExpTraceFormula.IsSigma0 :=
  .bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
    (.bdAllLt _ (.bdExLt _ (.and (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)
      (ExpArith.isSigma0_seqAtEqFormula _ _ _ _)))))

private lemma snoc2_elim0 {α : Type*} (a b : α) :
    Fin.snoc (Fin.snoc Fin.elim0 a) b = ![a, b] := by
  ext ⟨(_ | _ | _), h⟩ <;> first | rfl | omega

private lemma holds_superExpTraceFormula_iff {M₀ : Type*} [ExpArith M₀] {𝒮 : Set (Set M₀)}
    (hI0 : ModelsISigma 0 M₀ 𝒮) (N K : M₀) :
    superExpTraceFormula.Holds ![N, K] Fin.elim0 ↔
      ∃ c < ExpArith.exp2 (K * (N + 1)), ExpArith.seqAt K c 0 = 1 ∧
        ∀ i < N, ExpArith.seqAt K c (i + 1) = ExpArith.exp2 (ExpArith.seqAt K c i) := by
  simp only [superExpTraceFormula_def, L2Formula.holds_bdExLt, L2Formula.holds_and,
    L2Formula.holds_bdAllLt, ExpArith.holds_seqAtEqFormula_iff hI0, L2Term.eval_var,
    L2Term.eval_exp2, L2Term.eval_mul, L2Term.eval_add, L2Term.eval_one, L2Term.eval_zero]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun i ↦ imp_congr_right fun _ ↦ ?_
  have hv (u : M₀) : Fin.snoc (Fin.snoc (Fin.snoc ![N, K] c) i) u = ![N, K, c, i, u] := by
    ext ⟨(_ | _ | _ | _ | _ | _), h⟩ <;> first | rfl | omega
  simp only [hv]; exact ⟨fun ⟨_, _, hu, hnext⟩ ↦ hu ▸ hnext,
    fun hnext ↦ ⟨ExpArith.seqAt K c i, ExpArith.seqAt_lt hI0 K c i, rfl, hnext⟩⟩

private lemma iterExpTwo_lt_expTowerTwo_nat (j r : ℕ) (hr : 2 * j + 4 ≤ r) :
    Nat.iterExpTwo j r < Nat.expTowerTwo r := by
  have hself : ∀ m : ℕ, m + 1 ≤ Nat.expTowerTwo m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have := (Nat.expTowerTwo m).lt_two_pow_self; simp only [Nat.expTowerTwo_succ]; omega
  have h2pow : ∀ k : ℕ, 2 * (k + 1) ≤ 2 ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => decide
    | succ k ih => have := Nat.one_le_two_pow (n := k + 1); rw [pow_succ]; omega
  have hrs : r ≤ Nat.expTowerTwo (r - j - 2 + 1) := by
    rw [Nat.expTowerTwo_succ]
    exact le_trans (by omega : r ≤ 2 * (r - j - 2 + 1))
      (le_trans (h2pow (r - j - 2)) (Nat.pow_le_pow_right (by decide) (hself (r - j - 2))))
  calc Nat.iterExpTwo j r
      ≤ Nat.iterExpTwo j (Nat.expTowerTwo (r - j - 2 + 1)) := Nat.monotone_iterExpTwo j hrs
    _ = Nat.iterExpTwo (j + (r - j - 2 + 2)) 0 := by
        rw [Nat.expTowerTwo_eq_iterExpTwo, ← Nat.iterExpTwo_add]
    _ = Nat.iterExpTwo r 0 := by rw [show j + (r - j - 2 + 2) = r by omega]
    _ < Nat.expTowerTwo r := by
        rw [Nat.expTowerTwo_eq_iterExpTwo]; exact Nat.lt_iterExpTwo_succ_self r 0

/-- Hypothesis-sharpness witness under standard Lean axioms for Kohlenbach's conservativity
theorem: `(ElemCut, ElemCut.Delta1Def)` models $\mathsf{RCA}_0^*$, yet the explicit closed sentence
`superExpTowerSentence : L2FullFormula 0 0` holds in every `TypeStructure` modeling
$\mathsf{RCA}_0^\omega$ (via $\mathsf{I}\Sigma^0_1$ primitive recursion) and fails in
`(ElemCut, ElemCut.Delta1Def)`. -/
theorem kohlenbach_sharpness_elemCut_rca0star :
    ModelsRCA0Star ElemCut ElemCut.Delta1Def ∧
    (∀ M : TypeStructure, M.IsRCA0Omega →
      superExpTowerSentence.Holds M.omegaModel Fin.elim0 Fin.elim0) ∧
    ¬ superExpTowerSentence.Holds ElemCut.Delta1Def Fin.elim0 Fin.elim0 := by
  refine ⟨ElemCut.modelsRCA0Star, fun M hRCA ↦ ?_, fun hElem ↦ ?_⟩
  · obtain ⟨-, -, -, -, hI1⟩ := M.isRCA0Omega_iff.mp hRCA
    have hI0 : ModelsISigma 0 M.natCarrier M.omegaModel := fun φ hφ ↦ hI1 φ (.of_isSigma0 hφ)
    rw [superExpTowerSentence_def, L2Formula.holds_toFull_iff, L2Formula.holds_all]
    intro N; rw [L2Formula.holds_ex]
    let step : L2Formula 3 0 := .eq (.var 2) (.exp2 (.var 1))
    obtain ⟨K, c, hc, h0, hstep⟩ := ModelsISigma.exists_primRec_trace hI0 hI1 step (.eq _ _)
      Fin.elim0 Fin.elim0 (fun j ↦ Fin.elim0 j) 1 N fun _ _ s ↦ ⟨ExpArith.exp2 s, rfl⟩
    exact ⟨K, by rw [snoc2_elim0, holds_superExpTraceFormula_iff hI0]; exact ⟨c, hc, h0, hstep⟩⟩
  · rw [superExpTowerSentence_def, L2Formula.holds_toFull_iff, L2Formula.holds_all] at hElem
    obtain ⟨K, hK⟩ := L2Formula.holds_ex _ _ _ |>.mp (hElem ElemCut.omega)
    refine ElemCut.holds_pi2_false_of_super_elementary superExpTraceFormula
      isSigma0_superExpTraceFormula (fun j ↦ ?_) ⟨K, snoc2_elim0 ElemCut.omega K ▸ hK⟩
    rw [Filter.eventually_atTop]
    refine ⟨2 * (j + 1) + 4, fun r hr K hK hhold ↦ ?_⟩
    obtain ⟨c, _, hc0, hcstep⟩ :=
      (holds_superExpTraceFormula_iff (modelsISigma_nat 0 ∅) r K).mp hhold
    have htrace : ∀ i ≤ r, ExpArith.seqAt K c i = Nat.expTowerTwo i := fun i _ ↦ by
      induction i with
      | zero => exact hc0.trans Nat.expTowerTwo_zero.symm
      | succ i ih => rw [hcstep i (by omega), ih (by omega)]; exact (Nat.expTowerTwo_succ i).symm
    have hlt_expK : Nat.expTowerTwo r < 2 ^ K :=
      htrace r le_rfl ▸ ExpArith.seqAt_lt (modelsISigma_nat 0 ∅) K c r
    exact lt_irrefl _ (lt_trans hlt_expK (lt_of_le_of_lt
      ((Nat.iterExpTwo_succ j r).symm ▸ Nat.pow_le_pow_right (by decide) hK)
      (iterExpTwo_lt_expTowerTwo_nat (j + 1) r hr)))

/-- `ModelsWKL0` in `kohlenbach_muc_conservative_over_wkl0` cannot be weakened to
`ModelsRCA0Star`: there is a second-order structure modeling $\mathsf{RCA}_0^*$ that refutes a
closed `L2FullFormula 0 0` sentence valid in every `TypeStructure` modeling
$\mathsf{RCA}_0^\omega + (\mathsf{MUC})$. -/
theorem not_kohlenbach_muc_conservative_over_rca0Star :
    ¬ (∀ (M₀ : Type) [ExpArith M₀] (𝒮 : Set (Set M₀)),
      ModelsRCA0Star M₀ 𝒮 →
      ∀ φ : L2FullFormula 0 0,
        (∀ M : TypeStructure, M.IsRCA0Omega → M.ModelsMUC →
          φ.Holds M.omegaModel Fin.elim0 Fin.elim0) →
        φ.Holds 𝒮 Fin.elim0 Fin.elim0) := by
  intro h
  exact kohlenbach_sharpness_elemCut_rca0star.2.2
    (h ElemCut ElemCut.Delta1Def kohlenbach_sharpness_elemCut_rca0star.1 superExpTowerSentence
      fun M hRCA _ ↦ kohlenbach_sharpness_elemCut_rca0star.2.1 M hRCA)

end BaseAndSharpness

/-! ### 3. Conservativity over $\mathsf{WKL}_0$ and Consistency of $\mathsf{C}_{\mathrm{inj}}$ -/

section ConservativityAndConsistency

/-- **Kohlenbach's $\mathcal{L}_2$-Conservativity of $\mathsf{RCA}_0^\omega + (\mathsf{MUC})$ over
$\mathsf{WKL}_0$** (U. Kohlenbach, *Higher order reverse mathematics*, in *Reverse Mathematics
2001*, Lect. Notes Log. 21, Assoc. Symbol. Logic, 2005, pp. 281--295, Proposition 3.15):
every closed second-order sentence `phi : L2FullFormula 0 0` whose $\omega$-model projection holds
in all finite-type structures `M : TypeStructure` satisfying `M.IsRCA0Omega` and `M.ModelsMUC` holds
in every two-sorted $\mathcal{L}_2^{\mathrm{exp}}$-structure `(M0, S)` satisfying
`ModelsWKL0 M0 S`. Proved unconditionally via `TypeStructure.ecf` under standard Lean axioms. -/
theorem kohlenbach_muc_conservative_over_wkl0 :
    ∀ {M0 : Type} [ExpArith M0] {S : Set (Set M0)},
      ModelsWKL0 M0 S →
      ∀ phi : L2FullFormula 0 0,
        (∀ M : TypeStructure, M.IsRCA0Omega → M.ModelsMUC →
          phi.Holds M.omegaModel Fin.elim0 Fin.elim0) →
        phi.Holds S Fin.elim0 Fin.elim0 :=
  kohlenbach_muc_conservative_over_wkl0_proved

/-- **Normann--Sanders Consistency of $\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1} +
\mathsf{C}_{\mathrm{inj}}$** (D. Normann and S. Sanders, *On the uncountability of $\mathbb{R}$*,
J. Symbolic Logic 87 (2022), no. 4, 1474--1521, Theorem 3.26):
there exists an extensional finite-type structure `M : TypeStructure` modeling full second-order
higher-order arithmetic `M.IsZ2Omega`, quantifier-free choice `M.ModelsQFAC01`, and the
countable-injection principle `M.ModelsCInj` on Cantor space. Proved unconditionally via
`TypeStructure.kleeneHEO` under standard Lean axioms. -/
theorem normannSanders_z2Omega_models_qfac01_cInj :
    ∃ M : TypeStructure, M.IsZ2Omega ∧ M.ModelsQFAC01 ∧ M.ModelsCInj :=
  normannSanders_z2Omega_models_qfac01_cInj_proved

end ConservativityAndConsistency

/-! ### 4. Consequences -/

section ConservativityCorollaries

/-- Sentence-first form of Kohlenbach's conservativity theorem: any closed `L2FullFormula 0 0`
sentence holding across all `TypeStructure` models of $\mathsf{RCA}_0^\omega + (\mathsf{MUC})$
holds in all two-sorted models `(M₀, 𝒮)` of $\mathsf{WKL}_0$. -/
theorem kohlenbach_muc_conservative_over_wkl0_all (φ : L2FullFormula 0 0)
    (hφ : ∀ M : TypeStructure, M.IsRCA0Omega → M.ModelsMUC →
      φ.Holds M.omegaModel Fin.elim0 Fin.elim0) :
    ∀ (M₀ : Type) [ExpArith M₀] (𝒮 : Set (Set M₀)),
      ModelsWKL0 M₀ 𝒮 → φ.Holds 𝒮 Fin.elim0 Fin.elim0 :=
  fun _ _ _ hWKL ↦ kohlenbach_muc_conservative_over_wkl0 hWKL φ hφ

/-- Specialization of Kohlenbach's conservativity theorem to standard $\omega$-models
$(\mathbb{N}, \mathcal{S}) \vDash \mathsf{WKL}_0$. -/
theorem kohlenbach_muc_conservative_over_wkl0_nat {𝒮 : Set (Set ℕ)}
    (hWKL : ModelsWKL0 ℕ 𝒮) (φ : L2FullFormula 0 0)
    (hφ : ∀ M : TypeStructure, M.IsRCA0Omega → M.ModelsMUC →
      φ.Holds M.omegaModel Fin.elim0 Fin.elim0) :
    φ.Holds 𝒮 Fin.elim0 Fin.elim0 :=
  kohlenbach_muc_conservative_over_wkl0 hWKL φ hφ

/-- Separation of $\mathsf{C}_{\mathrm{inj}}$ from $\mathsf{C}_{\mathrm{bij}}$ over
$\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1}$: there exists a `TypeStructure` modeling
$\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1} + \mathsf{C}_{\mathrm{inj}}$ that refutes
$\mathsf{C}_{\mathrm{bij}}$. -/
theorem normannSanders_z2Omega_models_qfac01_cInj_not_cBij :
    ∃ M : TypeStructure, M.IsZ2Omega ∧ M.ModelsQFAC01 ∧ M.ModelsCInj ∧ ¬ M.ModelsCBij :=
  let ⟨M, hZ2, hAC01, hCInj⟩ := normannSanders_z2Omega_models_qfac01_cInj
  ⟨M, hZ2, hAC01, hCInj, IsRCA0Omega.not_modelsCBij_of_modelsQFAC01 hZ2.1.1 hAC01⟩

/-- The implication $\mathsf{C}_{\mathrm{inj}} \to \mathsf{C}_{\mathrm{bij}}$ is unprovable in
$\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1}$. -/
theorem not_z2Omega_qfac01_imp_cBij_of_cInj :
    ¬ (∀ M : TypeStructure, M.IsZ2Omega → M.ModelsQFAC01 → M.ModelsCInj → M.ModelsCBij) :=
  fun h ↦ let ⟨M, hZ2, hAC01, hCInj, hnotBij⟩ :=
    normannSanders_z2Omega_models_qfac01_cInj_not_cBij
  hnotBij (h M hZ2 hAC01 hCInj)

end ConservativityCorollaries
end PaperLib.TypeStructure
end
end
