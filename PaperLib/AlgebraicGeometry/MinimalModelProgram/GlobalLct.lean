module

public import PaperLib.AlgebraicGeometry.Cohomology.KodairaAkizukiNakano
public import PaperLib.AlgebraicGeometry.MinimalModelProgram.Singularities

import TauCeti.AlgebraicGeometry.CartierDivisor.Degree

/-!
# Global, Pluri-, and Local Log Canonical Thresholds and Smooth Fano Unobstructedness

standard Lean axioms Layer 3 foundations for global, pluri-, and punctual log canonical
thresholds on canonical
`SchemeWeilDivisor` infrastructure, together with (under standard Lean axioms) Akizuki–Nakano
unobstructedness for
smooth projective Fano varieties in characteristic zero:

1. **Extended (`ℝ≥0∞`-valued), pluri-, and global log canonical thresholds**:
   `SchemeWeilDivisor.extendedLogCanonicalThreshold` guards the `M = 0` (`⊤`) and non-lc (`0`)
   regimes with zero real-`sSup` junk values. On this basis we define
   `SchemeWeilDivisor.pluriLogCanonicalThreshold` over arbitrary divisor families,
   `SchemeWeilDivisor.effectiveLinearSystem`, and Tian's $\alpha$-invariant / Cheltsov's global
   log canonical threshold `SchemeWeilDivisor.globalLogCanonicalThreshold`, proving antitonicity,
   positive scaling homogeneity (`r⁻¹ • glct`), boundary antitonicity, and uniform lower bounds.
2. **Finite-stratification uniform lower bounds**: a finite cover with strictly positive
   stratumwise lower bounds (in `ℝ` or `ℝ≥0∞`) yields a uniform strictly positive lower bound,
   contrasted with an explicit countable-cover sharpness counterexample on `ℕ`.
3. **Local / punctual log canonical thresholds and smoothness–multiplicity lower bound**:
   `SchemeWeilDivisor.ForallLocalLogDiscrepancy`, `SchemeWeilDivisor.IsLogCanonicalAt`,
   `SchemeWeilDivisor.localLctAdmissibleSet`, and `SchemeWeilDivisor.localLogCanonicalThreshold`.
   We prove the global-to-local identity `elct = ⨅ p, lct_p` (hence `glct ≤ lct_p`), the sharp
   multiplicity–discrepancy lower bound (`ord_E(M) ≤ m · A(E) ⟹ 1/m ≤ lct_p`, with `lct_p = ⊤`
   when `m = 0` or `p ∉ Supp(M)`), exact evaluations on `ℙ¹_k` (`glct(ℙ¹_k, 0; -K) = 1/2`), and
   explicit sharpness counterexamples on `ℙ¹_ℚ`.
4. **standard Lean axioms Akizuki–Nakano unobstructedness for smooth projective Fano
   varieties**: using
   `AlgebraicGeometry.akizuki_nakano_vanishing_ample` in characteristic zero, we prove
   `H^q(X, Ω^{d-1}_{X/k} ⊗ ω_{X/k}^∨) = 0` for all `q ≥ 2`, structure-sheaf acyclicity
   `H^q(X, 𝒪_X) = 0` for all `q ≥ 1`, transfer along `𝒯_{X/k} ≅ Ω^{d-1}_{X/k} ⊗ ω_{X/k}^∨`,
   direct `d = 1` tangent vanishing, and instantiations on `ℙ¹_ℚ`.

## Main declarations

- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.extendedLogCanonicalThreshold`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.pluriLogCanonicalThreshold`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.effectiveLinearSystem`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.globalLogCanonicalThreshold`.
- `TauCeti.AlgebraicGeometry.exists_pos_le_of_finite_cover_real`,
  `TauCeti.AlgebraicGeometry.exists_pos_le_of_finite_cover_ennreal`,
  `TauCeti.AlgebraicGeometry.pos_iInf_of_finite_cover_ennreal`,
  `TauCeti.AlgebraicGeometry.not_exists_pos_le_nat_inv_succ_real`,
  `TauCeti.AlgebraicGeometry.iInf_nat_inv_succ_ennreal_eq_zero`.
- `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.ForallLocalLogDiscrepancy`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.IsLogCanonicalAt`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.localLctAdmissibleSet`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.localLogCanonicalThreshold`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.extendedLogCanonicalThreshold_eq_iInf_local`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.inv_le_localLogCanonicalThreshold_of_pullback_le`,
  `TauCeti.AlgebraicGeometry.SchemeWeilDivisor.localLogCanonicalThreshold_eq_top_of_notMem_support`.
- `TauCeti.AlgebraicGeometry.globalLogCanonicalThreshold_projectiveLine_inf_eq_one`,
  `TauCeti.AlgebraicGeometry.globalLogCanonicalThreshold_projectiveLine_anticanonical_eq_half`,
  `TauCeti.AlgebraicGeometry.localLogCanonicalThreshold_projectiveLine_sharpness_global_lt_local`,
  `TauCeti.AlgebraicGeometry.localLogCanonicalThreshold_projectiveLine_sharpness_klt_discrepancy`,
  `TauCeti.AlgebraicGeometry.localLogCanonicalThreshold_projectiveLine_sharpness_notMem_support`.
- `AlgebraicGeometry.subsingleton_cohomology_exteriorDifferentials_pred_tensor_anticanonical`,
  `AlgebraicGeometry.subsingleton_cohomology_exterior_pred_tensor_anticanonical_of_fano`,
  `AlgebraicGeometry.isCohomologicallyAcyclic_unit_of_isSmoothFanoOver`,
  `AlgebraicGeometry.subsingleton_cohomology_unit_of_isSmoothFanoOver`,
  `AlgebraicGeometry.subsingleton_cohomology_tangent_of_iso_exterior`,
  `AlgebraicGeometry.relativeTangentSheafIsoExteriorZeroTensorAnticanonical`,
  `AlgebraicGeometry.subsingleton_cohomology_two_tangent_projectiveLine_rat_of_akizukiNakano`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open scoped ENNReal

universe u

namespace TauCeti.AlgebraicGeometry
noncomputable section

private lemma ennreal_mul_iInf {ι : Sort*} {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (f : ι → ℝ≥0∞) : a * (⨅ i, f i) = ⨅ i, a * f i := by
  refine le_antisymm (le_iInf fun i ↦ mul_le_mul' le_rfl (iInf_le f i)) ?_
  have h : a⁻¹ * (⨅ i, a * f i) ≤ ⨅ i, f i :=
    le_iInf fun i ↦ (mul_le_mul' le_rfl (iInf_le (fun j ↦ a * f j) i)).trans
      (by rw [← mul_assoc, ENNReal.inv_mul_cancel ha0 hat, one_mul])
  calc (⨅ i, a * f i) = a * (a⁻¹ * (⨅ i, a * f i)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel ha0 hat, one_mul]
    _ ≤ a * (⨅ i, f i) := mul_le_mul' le_rfl h

private lemma iSup₂_ofReal_mul_image {S T : Set ℝ} {r : ℝ} (hr : 0 < r)
    (hST : ∀ t : ℝ, t ∈ S ↔ r * t ∈ T) :
    (⨆ t ∈ S, ENNReal.ofReal t) = (ENNReal.ofReal r)⁻¹ * ⨆ s ∈ T, ENNReal.ofReal s := by
  rw [ENNReal.mul_iSup]; simp_rw [ENNReal.mul_iSup]
  refine le_antisymm (iSup₂_le fun t ht ↦ le_iSup₂_of_le (r * t) ((hST t).mp ht) ?_)
    (iSup₂_le fun s hs ↦ le_iSup₂_of_le (r⁻¹ * s)
      ((hST _).mpr <| by rwa [mul_inv_cancel_left₀ hr.ne']) ?_)
  · rw [ENNReal.ofReal_mul hr.le, ← mul_assoc,
      ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top, one_mul]
  · rw [ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), ENNReal.ofReal_inv_of_pos hr]

/-! ### Part 1: Extended, Pluri-, and Global Log Canonical Thresholds -/
namespace SchemeWeilDivisor
section EffectiveLinearSystem
open SchemeRealWeilDivisor
variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X]

/-- The **effective `ℝ`-linear system** `|L|_{≥ 0, ℝ} = { D ≥ 0 | D ∼_ℝ L }`. -/
def effectiveLinearSystem (L : SchemeRealWeilDivisor X) : Set (SchemeRealWeilDivisor X) :=
  { D : SchemeRealWeilDivisor X | 0 ≤ D ∧ IsRLinearEquiv D L }

/-- Definitional unfolding of `SchemeWeilDivisor.effectiveLinearSystem`. -/
theorem effectiveLinearSystem_def (L : SchemeRealWeilDivisor X) :
    effectiveLinearSystem L = { D : SchemeRealWeilDivisor X | 0 ≤ D ∧ IsRLinearEquiv D L } := rfl

@[simp, grind =] theorem mem_effectiveLinearSystem_iff {D L : SchemeRealWeilDivisor X} :
    D ∈ effectiveLinearSystem L ↔ 0 ≤ D ∧ IsRLinearEquiv D L := Iff.rfl

/-- Positive scaling of the effective `ℝ`-linear system: `|r L|_{≥ 0, ℝ} = r • |L|_{≥ 0, ℝ}`. -/
theorem effectiveLinearSystem_smul_pos {L : SchemeRealWeilDivisor X} {r : ℝ} (hr : 0 < r) :
    effectiveLinearSystem (r • L) = (r • ·) '' effectiveLinearSystem L := by
  ext D; simp only [mem_effectiveLinearSystem_iff, Set.mem_image]
  refine ⟨fun ⟨hD0, hlin⟩ ↦ ⟨r⁻¹ • D, ⟨smul_nonneg (inv_nonneg.mpr hr.le) hD0, ?_⟩,
    smul_inv_smul₀ hr.ne' D⟩, fun ⟨E, ⟨hE0, hlin⟩, hEq⟩ ↦ hEq ▸
    ⟨smul_nonneg hr.le hE0, hlin.smul r⟩⟩
  simpa [inv_smul_smul₀ hr.ne'] using hlin.smul r⁻¹

/-- `ℝ`-linearly equivalent divisors determine the same effective `ℝ`-linear system. -/
theorem effectiveLinearSystem_eq_of_isRLinearEquiv {L₁ L₂ : SchemeRealWeilDivisor X}
    (h : IsRLinearEquiv L₁ L₂) : effectiveLinearSystem L₁ = effectiveLinearSystem L₂ :=
  Set.ext fun _ ↦ and_congr_right fun _ ↦ ⟨fun h1 ↦ h1.trans h, fun h2 ↦ h2.trans h.symm⟩
end EffectiveLinearSystem

section GlobalLct
open SchemeRealWeilDivisor

variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]

section Defs
variable (K_X : SchemeWeilDivisor X) (Δ M L : SchemeRealWeilDivisor X)

/-- The `ℝ≥0∞`-valued **extended log canonical threshold**
`⨆ t ∈ lctAdmissibleSet k K_X Δ M, ENNReal.ofReal t` (`⊤` when `M = 0` on an lc pair). -/
def extendedLogCanonicalThreshold : ℝ≥0∞ :=
  ⨆ t ∈ lctAdmissibleSet k K_X Δ M, ENNReal.ofReal t

/-- Definitional unfolding of `SchemeWeilDivisor.extendedLogCanonicalThreshold`. -/
theorem extendedLogCanonicalThreshold_def :
    extendedLogCanonicalThreshold k K_X Δ M =
      ⨆ t ∈ lctAdmissibleSet k K_X Δ M, ENNReal.ofReal t := rfl

/-- The `m`-th **pluri-log canonical threshold** of `(X, Δ)` over a divisor family `𝒟` in `ℝ≥0∞`. -/
def pluriLogCanonicalThreshold (m : ℕ+) (𝒟 : Set (SchemeRealWeilDivisor X)) : ℝ≥0∞ :=
  ⨅ D ∈ 𝒟, extendedLogCanonicalThreshold k K_X Δ ((m : ℝ)⁻¹ • D)

/-- Definitional unfolding of `SchemeWeilDivisor.pluriLogCanonicalThreshold`. -/
theorem pluriLogCanonicalThreshold_def (m : ℕ+) (𝒟 : Set (SchemeRealWeilDivisor X)) :
    pluriLogCanonicalThreshold k K_X Δ m 𝒟 =
      ⨅ D ∈ 𝒟, extendedLogCanonicalThreshold k K_X Δ ((m : ℝ)⁻¹ • D) := rfl

/-- Tian's `α`-invariant / Cheltsov's **global log canonical threshold**
`glct(X, Δ; L) = ⨅ m : ℕ+, pluriLogCanonicalThreshold k K_X Δ m |m L|_{≥ 0, ℝ}` in `ℝ≥0∞`. -/
def globalLogCanonicalThreshold : ℝ≥0∞ :=
  ⨅ m : ℕ+, pluriLogCanonicalThreshold k K_X Δ m (effectiveLinearSystem ((m : ℝ) • L))

/-- Definitional unfolding of `SchemeWeilDivisor.globalLogCanonicalThreshold`. -/
theorem globalLogCanonicalThreshold_def :
    globalLogCanonicalThreshold k K_X Δ L =
      ⨅ m : ℕ+, pluriLogCanonicalThreshold k K_X Δ m (effectiveLinearSystem ((m : ℝ) • L)) := rfl
end Defs

variable {K_X : SchemeWeilDivisor X} {Δ Δ₁ Δ₂ M L L₁ L₂ : SchemeRealWeilDivisor X}

/-- Any `t ≥ 0` with `(X, Δ + t • M)` lc bounds `extendedLogCanonicalThreshold` from below. -/
theorem le_extendedLogCanonicalThreshold_of_isLogCanonical {t : ℝ} (ht : 0 ≤ t)
    (hlc : IsLogCanonical k K_X (Δ + t • M)) :
    ENNReal.ofReal t ≤ extendedLogCanonicalThreshold k K_X Δ M :=
  le_iSup₂_of_le t ((mem_lctAdmissibleSet_iff k).mpr ⟨ht, hlc⟩) le_rfl

/-- On any log canonical pair `(X, Δ)`, `extendedLogCanonicalThreshold k K_X Δ 0 = ⊤`. -/
theorem extendedLogCanonicalThreshold_zero (hlc : IsLogCanonical k K_X Δ) :
    extendedLogCanonicalThreshold k K_X Δ 0 = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun a ha ↦ ?_)
  refine lt_of_lt_of_le ?_ (le_extendedLogCanonicalThreshold_of_isLogCanonical k
    (t := a.toReal + 1) (by positivity) (by simpa using hlc))
  calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha.ne).symm
    _ < ENNReal.ofReal (a.toReal + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one a.toReal)

/-- On an lc pair `(X, Δ)` and nonzero effective `M`, `extendedLogCanonicalThreshold` equals
`ENNReal.ofReal (logCanonicalThreshold k K_X Δ M)`. -/
theorem extendedLogCanonicalThreshold_eq_ofReal (hlc : IsLogCanonical k K_X Δ)
    (hM : 0 ≤ M) (hM_ne : M ≠ 0) :
    extendedLogCanonicalThreshold k K_X Δ M =
      ENNReal.ofReal (logCanonicalThreshold k K_X Δ M) := by
  refine le_antisymm (iSup₂_le fun _ ht ↦ ENNReal.ofReal_le_ofReal
    (le_logCanonicalThreshold_of_isLogCanonical k hM hM_ne ht.1 ht.2)) ?_
  by_cases htop : extendedLogCanonicalThreshold k K_X Δ M = ⊤
  · exact htop ▸ le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop, logCanonicalThreshold_def]
    exact csSup_le (lctAdmissibleSet_nonempty k hlc) fun _ ht ↦
      (ENNReal.ofReal_le_iff_le_toReal htop).mp
        (le_extendedLogCanonicalThreshold_of_isLogCanonical k ht.1 ht.2)

/-- Positive scaling homogeneity of `extendedLogCanonicalThreshold` for every `r > 0`. -/
theorem extendedLogCanonicalThreshold_smul_pos {r : ℝ} (hr : 0 < r) :
    extendedLogCanonicalThreshold k K_X Δ (r • M) =
      (ENNReal.ofReal r)⁻¹ * extendedLogCanonicalThreshold k K_X Δ M := by
  rw [extendedLogCanonicalThreshold_def, extendedLogCanonicalThreshold_def]
  refine iSup₂_ofReal_mul_image hr fun t ↦ ?_
  simp only [mem_lctAdmissibleSet_iff]
  exact ⟨fun ⟨ht0, hlc⟩ ↦ ⟨mul_nonneg hr.le ht0, by rwa [mul_comm, ← smul_smul]⟩,
    fun ⟨hrt0, hlc⟩ ↦ ⟨nonneg_of_mul_nonneg_right hrt0 hr, by rwa [smul_smul, mul_comm]⟩⟩

/-- Antitonicity of `extendedLogCanonicalThreshold` in the boundary divisor for effective `M`. -/
theorem extendedLogCanonicalThreshold_antitone_boundary (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂)
    (hRC_sub : IsRCartier (Δ₂ - Δ₁)) (hM : 0 ≤ M) :
    extendedLogCanonicalThreshold k K_X Δ₂ M ≤ extendedLogCanonicalThreshold k K_X Δ₁ M :=
  iSup₂_le fun _ ht ↦ le_extendedLogCanonicalThreshold_of_isLogCanonical k ht.1
    (ht.2.of_le k (add_nonneg hΔ₁ (smul_nonneg ht.1 hM)) (add_le_add hle le_rfl)
      (by rwa [show (Δ₂ + _ • M) - (Δ₁ + _ • M) = Δ₂ - Δ₁ by abel]))

/-- Equivalent multiplicative form `⨅ D ∈ 𝒟, (m : ℝ≥0∞) * elct(X, Δ; D)`. -/
theorem pluriLogCanonicalThreshold_eq_iInf_mul (m : ℕ+) (𝒟 : Set (SchemeRealWeilDivisor X)) :
    pluriLogCanonicalThreshold k K_X Δ m 𝒟 =
      ⨅ D ∈ 𝒟, (m : ℝ≥0∞) * extendedLogCanonicalThreshold k K_X Δ D := by
  rw [pluriLogCanonicalThreshold_def]
  refine iInf_congr fun D ↦ iInf_congr fun _ ↦ ?_
  have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
  rw [extendedLogCanonicalThreshold_smul_pos k (inv_pos.mpr hm),
    ENNReal.ofReal_inv_of_pos hm, inv_inv, ENNReal.ofReal_natCast]

@[simp, grind =] theorem pluriLogCanonicalThreshold_empty (m : ℕ+) :
    pluriLogCanonicalThreshold k K_X Δ m ∅ = ⊤ := by simp [pluriLogCanonicalThreshold_def]

@[simp, grind =] theorem pluriLogCanonicalThreshold_singleton (m : ℕ+)
    (D : SchemeRealWeilDivisor X) :
    pluriLogCanonicalThreshold k K_X Δ m {D} =
      extendedLogCanonicalThreshold k K_X Δ ((m : ℝ)⁻¹ • D) := by
  simp [pluriLogCanonicalThreshold_def]

@[simp, grind =] theorem pluriLogCanonicalThreshold_one (𝒟 : Set (SchemeRealWeilDivisor X)) :
    pluriLogCanonicalThreshold k K_X Δ 1 𝒟 =
      ⨅ D ∈ 𝒟, extendedLogCanonicalThreshold k K_X Δ D := by simp [pluriLogCanonicalThreshold_def]

/-- Antitonicity of `pluriLogCanonicalThreshold` under inclusions of divisor families. -/
theorem pluriLogCanonicalThreshold_antitone (m : ℕ+)
    {𝒟₁ 𝒟₂ : Set (SchemeRealWeilDivisor X)} (hsub : 𝒟₁ ⊆ 𝒟₂) :
    pluriLogCanonicalThreshold k K_X Δ m 𝒟₂ ≤ pluriLogCanonicalThreshold k K_X Δ m 𝒟₁ :=
  biInf_mono hsub

/-- Any member `D ∈ 𝒟` gives an upper bound on `pluriLogCanonicalThreshold`. -/
theorem pluriLogCanonicalThreshold_le_of_mem (m : ℕ+)
    {𝒟 : Set (SchemeRealWeilDivisor X)} {D : SchemeRealWeilDivisor X} (hD : D ∈ 𝒟) :
    pluriLogCanonicalThreshold k K_X Δ m 𝒟 ≤
      extendedLogCanonicalThreshold k K_X Δ ((m : ℝ)⁻¹ • D) :=
  biInf_le (fun E ↦ extendedLogCanonicalThreshold k K_X Δ ((m : ℝ)⁻¹ • E)) hD

/-- Uniform pointwise lower bounds across `𝒟` bound `pluriLogCanonicalThreshold` from below. -/
theorem le_pluriLogCanonicalThreshold_of_forall (m : ℕ+)
    {𝒟 : Set (SchemeRealWeilDivisor X)} {c : ℝ≥0∞}
    (hc : ∀ D ∈ 𝒟, c ≤ extendedLogCanonicalThreshold k K_X Δ ((m : ℝ)⁻¹ • D)) :
    c ≤ pluriLogCanonicalThreshold k K_X Δ m 𝒟 := le_iInf₂ hc

/-- Positive scaling homogeneity of `pluriLogCanonicalThreshold` under `𝒟 ↦ r • 𝒟` (`r > 0`). -/
theorem pluriLogCanonicalThreshold_smul_image (m : ℕ+) (𝒟 : Set (SchemeRealWeilDivisor X))
    {r : ℝ} (hr : 0 < r) :
    pluriLogCanonicalThreshold k K_X Δ m ((r • ·) '' 𝒟) =
      (ENNReal.ofReal r)⁻¹ * pluriLogCanonicalThreshold k K_X Δ m 𝒟 := by
  have ha0 : (ENNReal.ofReal r)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hat : (ENNReal.ofReal r)⁻¹ ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne'
  rw [pluriLogCanonicalThreshold_def, pluriLogCanonicalThreshold_def, ennreal_mul_iInf ha0 hat]
  simp_rw [ennreal_mul_iInf ha0 hat, iInf_image]
  exact iInf_congr fun D ↦ iInf_congr fun _ ↦ by
    rw [smul_comm, extendedLogCanonicalThreshold_smul_pos k hr]

/-- Antitonicity of `pluriLogCanonicalThreshold` in the boundary for effective families. -/
theorem pluriLogCanonicalThreshold_antitone_boundary (m : ℕ+)
    {𝒟 : Set (SchemeRealWeilDivisor X)} (h𝒟 : ∀ D ∈ 𝒟, 0 ≤ D)
    (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) (hRC_sub : IsRCartier (Δ₂ - Δ₁)) :
    pluriLogCanonicalThreshold k K_X Δ₂ m 𝒟 ≤ pluriLogCanonicalThreshold k K_X Δ₁ m 𝒟 :=
  iInf₂_mono fun D hD ↦ extendedLogCanonicalThreshold_antitone_boundary k hΔ₁ hle hRC_sub
    (smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (h𝒟 D hD))

/-- `globalLogCanonicalThreshold k K_X Δ L = ⨅ D ∈ effectiveLinearSystem L, elct(X, Δ; D)`. -/
theorem globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem :
    globalLogCanonicalThreshold k K_X Δ L =
      ⨅ D ∈ effectiveLinearSystem L, extendedLogCanonicalThreshold k K_X Δ D := by
  have hlevel : ∀ m : ℕ+,
      pluriLogCanonicalThreshold k K_X Δ m (effectiveLinearSystem ((m : ℝ) • L)) =
        ⨅ D ∈ effectiveLinearSystem L, extendedLogCanonicalThreshold k K_X Δ D := fun m ↦ by
    have hm : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr m.pos
    rw [effectiveLinearSystem_smul_pos hm, pluriLogCanonicalThreshold_def, iInf_image]
    exact iInf_congr fun D ↦ iInf_congr fun _ ↦ by rw [inv_smul_smul₀ hm.ne']
  rw [globalLogCanonicalThreshold_def]; simp_rw [hlevel]; exact iInf_const

/-- `globalLogCanonicalThreshold` is bounded above by every level `m : ℕ+` pluri-threshold. -/
theorem globalLogCanonicalThreshold_le_pluriLogCanonicalThreshold (m : ℕ+) :
    globalLogCanonicalThreshold k K_X Δ L ≤
      pluriLogCanonicalThreshold k K_X Δ m (effectiveLinearSystem ((m : ℝ) • L)) :=
  iInf_le (fun n : ℕ+ ↦ pluriLogCanonicalThreshold k K_X Δ n (effectiveLinearSystem ((n : ℝ) • L)))
    m

/-- Any effective `D ∼_ℝ L` bounds `glct(X, Δ; L)` from above. -/
theorem globalLogCanonicalThreshold_le_of_mem {D : SchemeRealWeilDivisor X}
    (hD : D ∈ effectiveLinearSystem L) :
    globalLogCanonicalThreshold k K_X Δ L ≤ extendedLogCanonicalThreshold k K_X Δ D := by
  rw [globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem]
  exact biInf_le (fun E ↦ extendedLogCanonicalThreshold k K_X Δ E) hD

/-- Uniform lower bounds over `|L|_{≥ 0, ℝ}` bound `glct(X, Δ; L)` from below. -/
theorem le_globalLogCanonicalThreshold_of_forall {c : ℝ≥0∞}
    (hc : ∀ D ∈ effectiveLinearSystem L, c ≤ extendedLogCanonicalThreshold k K_X Δ D) :
    c ≤ globalLogCanonicalThreshold k K_X Δ L := by
  rw [globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem]; exact le_iInf₂ hc

/-- `globalLogCanonicalThreshold` depends only on the `ℝ`-linear equivalence class of `L`. -/
theorem globalLogCanonicalThreshold_congr_isRLinearEquiv (h : IsRLinearEquiv L₁ L₂) :
    globalLogCanonicalThreshold k K_X Δ L₁ = globalLogCanonicalThreshold k K_X Δ L₂ := by
  rw [globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem,
    globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem,
    effectiveLinearSystem_eq_of_isRLinearEquiv h]

/-- Positive scaling homogeneity: `glct(X, Δ; r • L) = (ENNReal.ofReal r)⁻¹ * glct(X, Δ; L)`. -/
theorem globalLogCanonicalThreshold_smul_pos {r : ℝ} (hr : 0 < r) :
    globalLogCanonicalThreshold k K_X Δ (r • L) =
      (ENNReal.ofReal r)⁻¹ * globalLogCanonicalThreshold k K_X Δ L := by
  rw [globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem,
    globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem,
    ← pluriLogCanonicalThreshold_one, ← pluriLogCanonicalThreshold_one,
    effectiveLinearSystem_smul_pos hr]
  exact pluriLogCanonicalThreshold_smul_image k 1 (effectiveLinearSystem L) hr

/-- Antitonicity of `globalLogCanonicalThreshold` in the boundary divisor. -/
theorem globalLogCanonicalThreshold_antitone_boundary (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂)
    (hRC_sub : IsRCartier (Δ₂ - Δ₁)) :
    globalLogCanonicalThreshold k K_X Δ₂ L ≤ globalLogCanonicalThreshold k K_X Δ₁ L := by
  rw [globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem,
    globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem]
  exact iInf₂_mono fun D hD ↦ extendedLogCanonicalThreshold_antitone_boundary k hΔ₁ hle hRC_sub hD.1

/-- If `|L|_{≥ 0, ℝ}` is empty, then `globalLogCanonicalThreshold k K_X Δ L = ⊤`. -/
theorem globalLogCanonicalThreshold_eq_top_of_empty (h : effectiveLinearSystem L = ∅) :
    globalLogCanonicalThreshold k K_X Δ L = ⊤ := by
  rw [globalLogCanonicalThreshold_eq_iInf_effectiveLinearSystem, h]; simp
end GlobalLct
end SchemeWeilDivisor

/-! ### Part 2: Finite-Stratification Uniform Lower Bounds and Countable Sharpness -/
section FiniteStratification

private lemma exists_gt_le_of_finite_cover {α ι S : Type*} [LinearOrder α] {z o : α}
    (hzo : z < o) (I : Finset ι) (T : ι → Set S) (f : S → α)
    (hcov : ∀ s : S, ∃ i ∈ I, s ∈ T i)
    (hpos : ∀ i ∈ I, ∃ c : α, z < c ∧ ∀ s ∈ T i, c ≤ f s) :
    ∃ c : α, z < c ∧ ∀ s : S, c ≤ f s := by
  classical
  choose c hcpos hcle using fun i (hi : i ∈ I) ↦ hpos i hi
  by_cases hI : I.Nonempty
  · let vals : Finset α := I.attach.image fun i ↦ c i.1 i.2
    have hvals : vals.Nonempty := hI.attach.image _
    refine ⟨vals.min' hvals, ?_, fun s ↦ ?_⟩
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem vals hvals)
      exact hi ▸ hcpos i.1 i.2
    · obtain ⟨i, hi, hs⟩ := hcov s
      have hmem : c i hi ∈ vals := Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩
      exact (Finset.min'_le vals _ hmem).trans (hcle i hi s hs)
  · exact ⟨o, hzo, fun s ↦ let ⟨i, hi, _⟩ := hcov s; (hI ⟨i, hi⟩).elim⟩

/-- **Finite-stratification uniform lower bound (in `ℝ`)**: a finite cover with strictly positive
stratumwise lower bounds yields a single strictly positive global lower bound. -/
theorem exists_pos_le_of_finite_cover_real {ι S : Type*} (I : Finset ι) (T : ι → Set S)
    (f : S → ℝ) (hcov : ∀ s : S, ∃ i ∈ I, s ∈ T i)
    (hpos : ∀ i ∈ I, ∃ c : ℝ, 0 < c ∧ ∀ s ∈ T i, c ≤ f s) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : S, c ≤ f s :=
  exists_gt_le_of_finite_cover (zero_lt_one (α := ℝ)) I T f hcov hpos

/-- **Finite-stratification uniform lower bound (in `ℝ≥0∞`)**: a finite cover with strictly positive
stratumwise lower bounds yields a single strictly positive global lower bound. -/
theorem exists_pos_le_of_finite_cover_ennreal {ι S : Type*} (I : Finset ι) (T : ι → Set S)
    (f : S → ℝ≥0∞) (hcov : ∀ s : S, ∃ i ∈ I, s ∈ T i)
    (hpos : ∀ i ∈ I, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ s ∈ T i, c ≤ f s) :
    ∃ c : ℝ≥0∞, 0 < c ∧ ∀ s : S, c ≤ f s :=
  exists_gt_le_of_finite_cover (zero_lt_one (α := ℝ≥0∞)) I T f hcov hpos

/-- Under a finite stratification with strictly positive lower bounds, `0 < ⨅ s, f s`. -/
theorem pos_iInf_of_finite_cover_ennreal {ι S : Type*} (I : Finset ι) (T : ι → Set S)
    (f : S → ℝ≥0∞) (hcov : ∀ s : S, ∃ i ∈ I, s ∈ T i)
    (hpos : ∀ i ∈ I, ∃ c : ℝ≥0∞, 0 < c ∧ ∀ s ∈ T i, c ≤ f s) :
    0 < ⨅ s : S, f s :=
  let ⟨_, hc0, hcle⟩ := exists_pos_le_of_finite_cover_ennreal I T f hcov hpos
  lt_of_lt_of_le hc0 (le_iInf hcle)

/-- **Sharpness counterexample on `ℕ` (`ℝ`)**: `((n + 1 : ℕ) : ℝ)⁻¹ > 0` for every `n`, yet no
uniform strictly positive lower bound exists over the countable singleton cover of `ℕ`. -/
theorem not_exists_pos_le_nat_inv_succ_real :
    (∀ n : ℕ, (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹) ∧
      ¬ ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := by
  refine ⟨fun n ↦ inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)), fun ⟨c, hc0, hle⟩ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_gt c⁻¹
  have h2 : ((n + 1 : ℕ) : ℝ)⁻¹ < c := by
    rw [inv_lt_comm₀ (Nat.cast_pos.mpr (Nat.succ_pos n)) hc0]
    exact hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  linarith [hle n]

/-- **Sharpness counterexample on `ℕ` (`ℝ≥0∞`)**: `((n + 1 : ℕ) : ℝ≥0∞)⁻¹ > 0` for every `n`, yet
`⨅ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = 0`. -/
theorem iInf_nat_inv_succ_ennreal_eq_zero :
    (∀ n : ℕ, (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ∧
      (⨅ n : ℕ, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) = 0 := by
  refine ⟨fun n ↦ ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1)),
    le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le⟩
  rw [zero_add]
  obtain ⟨n, hn⟩ := exists_nat_gt (ε : ℝ)⁻¹
  refine (iInf_le (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ≥0∞)⁻¹) n).trans ?_
  have hlt : ((n + 1 : ℕ) : ℝ)⁻¹ < (ε : ℝ) := by
    rw [inv_lt_comm₀ (Nat.cast_pos.mpr (Nat.succ_pos n)) (NNReal.coe_pos.mpr hε)]
    exact hn.trans (by exact_mod_cast Nat.lt_succ_self n)
  have hcast : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((n + 1 : ℕ) : ℝ)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)), ENNReal.ofReal_natCast]
  rw [hcast, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal hlt.le
end FiniteStratification

/-! ### Part 3: Local / Punctual Log Canonical Threshold and Smoothness–Multiplicity Bound -/
namespace SchemeWeilDivisor
section LocalLct
open SchemeRealWeilDivisor

variable (k : Type u) [Field k] {X : Scheme.{u}} [Scheme.Over X (Spec (.of k))]
  [IsIntegral X] [IsNormalScheme X] [IsNoetherian X] [LocallyOfFiniteType (X ↘ Spec (.of k))]

section LocalDefs
variable (p : X) (K_X : SchemeWeilDivisor X) (Δ M : SchemeRealWeilDivisor X)

/-- Universal condition `P (logDiscrepancy f K_X Δ hRC K_Y y)` over all prime divisors `y` on
compatible `k`-modifications `f : Y ⟶ X` whose center on `X` contains `p` (`f y ⤳ p`). -/
def ForallLocalLogDiscrepancy (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (P : ℝ → Prop) : Prop :=
  ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
    [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
    [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
    IsCompatibleCanonicalDivisor k f K_X K_Y →
      ∀ y : CodimensionOnePoint Y, f (y : Y) ⤳ p → P (logDiscrepancy f K_X Δ hRC K_Y y)

/-- Definitional unfolding of `SchemeWeilDivisor.ForallLocalLogDiscrepancy`. -/
theorem forallLocalLogDiscrepancy_def (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ))
    (P : ℝ → Prop) :
    ForallLocalLogDiscrepancy k p K_X Δ hRC P =
      ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
        [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
        [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
        IsCompatibleCanonicalDivisor k f K_X K_Y →
          ∀ y : CodimensionOnePoint Y, f (y : Y) ⤳ p → P (logDiscrepancy f K_X Δ hRC K_Y y) := rfl

@[grind =] theorem forallLocalLogDiscrepancy_iff
    (hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ)) (P : ℝ → Prop) :
    ForallLocalLogDiscrepancy k p K_X Δ hRC P ↔
      ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
        [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
        [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
        IsCompatibleCanonicalDivisor k f K_X K_Y →
          ∀ y : CodimensionOnePoint Y, f (y : Y) ⤳ p → P (logDiscrepancy f K_X Δ hRC K_Y y) :=
  Iff.rfl

/-- `(X, Δ)` is **log canonical at `p`** if `K_X` is canonical, `0 ≤ Δ`, `K_X + Δ` is `ℝ`-Cartier,
and every prime divisor whose center contains `p` has log discrepancy `≥ 0`. -/
def IsLogCanonicalAt : Prop :=
  K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
    ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
      ForallLocalLogDiscrepancy k p K_X Δ hRC (0 ≤ ·)

/-- Definitional unfolding of `SchemeWeilDivisor.IsLogCanonicalAt`. -/
theorem isLogCanonicalAt_def :
    IsLogCanonicalAt k p K_X Δ = (K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
      ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
        ForallLocalLogDiscrepancy k p K_X Δ hRC (0 ≤ ·)) := rfl

/-- The admissible threshold set `{ t ≥ 0 | IsLogCanonicalAt k p K_X (Δ + t • M) }` at `p`. -/
def localLctAdmissibleSet : Set ℝ :=
  { t : ℝ | 0 ≤ t ∧ IsLogCanonicalAt k p K_X (Δ + t • M) }

/-- Definitional unfolding of `SchemeWeilDivisor.localLctAdmissibleSet`. -/
theorem localLctAdmissibleSet_def :
    localLctAdmissibleSet k p K_X Δ M =
      { t : ℝ | 0 ≤ t ∧ IsLogCanonicalAt k p K_X (Δ + t • M) } := rfl

/-- The **local (punctual) log canonical threshold** `lct_p(X, Δ; M)` in `ℝ≥0∞`. -/
def localLogCanonicalThreshold : ℝ≥0∞ :=
  ⨆ t ∈ localLctAdmissibleSet k p K_X Δ M, ENNReal.ofReal t

/-- Definitional unfolding of `SchemeWeilDivisor.localLogCanonicalThreshold`. -/
theorem localLogCanonicalThreshold_def :
    localLogCanonicalThreshold k p K_X Δ M =
      ⨆ t ∈ localLctAdmissibleSet k p K_X Δ M, ENNReal.ofReal t := rfl
end LocalDefs

variable {p : X} {K_X : SchemeWeilDivisor X} {Δ Δ₁ Δ₂ M L : SchemeRealWeilDivisor X}

@[grind =] theorem isLogCanonicalAt_iff :
    IsLogCanonicalAt k p K_X Δ ↔ K_X.IsCanonicalDivisor k ∧ 0 ≤ Δ ∧
      ∃ hRC : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ),
        ForallLocalLogDiscrepancy k p K_X Δ hRC (0 ≤ ·) := Iff.rfl

/-- Every pair log canonical at `p` has an `ℝ`-Cartier log canonical divisor. -/
theorem IsLogCanonicalAt.isRCartier (h : IsLogCanonicalAt k p K_X Δ) :
    IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ) := h.2.2.choose

/-- Global log canonicity implies local log canonicity at every point `p : X`. -/
theorem IsLogCanonical.isLogCanonicalAt (h : IsLogCanonical k K_X Δ) (p : X) :
    IsLogCanonicalAt k p K_X Δ :=
  ⟨h.1, h.2.1, h.2.2.choose, fun Y _ _ _ _ _ f _ _ K_Y hc y _ ↦ h.2.2.choose_spec Y f K_Y hc y⟩

/-- A pair `(X, Δ)` is globally log canonical iff it is log canonical at every point `p : X`. -/
theorem isLogCanonical_iff_forall_isLogCanonicalAt :
    IsLogCanonical k K_X Δ ↔ ∀ p : X, IsLogCanonicalAt k p K_X Δ := by
  refine ⟨fun h p ↦ h.isLogCanonicalAt k p, fun hall ↦ ?_⟩
  obtain ⟨p₀⟩ : Nonempty X := inferInstance
  have hp₀ := hall p₀
  exact ⟨hp₀.1, hp₀.2.1, hp₀.2.2.choose, fun Y _ _ _ _ _ f _ _ K_Y hc y ↦
    (hall (f (y : Y))).2.2.choose_spec Y f K_Y hc y specializes_rfl⟩

/-- Reducing a locally lc boundary by an effective `ℝ`-Cartier divisor preserves local lc. -/
theorem IsLogCanonicalAt.of_le (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂) (hRC_sub : IsRCartier (Δ₂ - Δ₁))
    (hlc : IsLogCanonicalAt k p K_X Δ₂) : IsLogCanonicalAt k p K_X Δ₁ := by
  have hRC₁ : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + Δ₁) := by
    rw [show WeilDivisor.toRealWeilDivisor K_X + Δ₁ =
      (WeilDivisor.toRealWeilDivisor K_X + Δ₂) - (Δ₂ - Δ₁) by abel]
    exact Submodule.sub_mem _ (hlc.isRCartier k) hRC_sub
  refine ⟨hlc.1, hΔ₁, hRC₁, fun Y _ _ _ _ _ f _ _ K_Y hc y hyp ↦ ?_⟩
  have h2eq : Δ₁ + (1 : ℝ) • (Δ₂ - Δ₁) = Δ₂ := by simp
  have hRC₂' : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + (Δ₁ + (1 : ℝ) • (Δ₂ - Δ₁))) :=
    h2eq.symm ▸ hlc.isRCartier k
  have hdiscr := logDiscrepancy_add_smul f K_X Δ₁ (Δ₂ - Δ₁) 1 hRC₁ hRC_sub hRC₂' K_Y y
  have hlc_y : 0 ≤ logDiscrepancy f K_X (Δ₁ + (1 : ℝ) • (Δ₂ - Δ₁)) hRC₂' K_Y y :=
    ((show ∀ D₁ D₂ h₁ h₂, D₁ = D₂ →
      logDiscrepancy f K_X D₁ h₁ K_Y y = logDiscrepancy f K_X D₂ h₂ K_Y y by
        rintro _ _ _ _ rfl; rfl) _ _ hRC₂' hlc.2.2.choose h2eq).symm ▸
      hlc.2.2.choose_spec Y f K_Y hc y hyp
  have hpb : (0 : ℝ) ≤ pullbackRCartier f (Δ₂ - Δ₁) hRC_sub y :=
    pullbackRCartier_nonneg f hRC_sub (sub_nonneg.mpr hle) y
  linarith

@[simp, grind =] theorem mem_localLctAdmissibleSet_iff {t : ℝ} :
    t ∈ localLctAdmissibleSet k p K_X Δ M ↔ 0 ≤ t ∧ IsLogCanonicalAt k p K_X (Δ + t • M) :=
  Iff.rfl

/-- Any `t ≥ 0` with `(X, Δ + t • M)` lc at `p` bounds `localLogCanonicalThreshold` from below. -/
theorem le_localLogCanonicalThreshold_of_isLogCanonicalAt {t : ℝ} (ht : 0 ≤ t)
    (hlc : IsLogCanonicalAt k p K_X (Δ + t • M)) :
    ENNReal.ofReal t ≤ localLogCanonicalThreshold k p K_X Δ M :=
  le_iSup₂_of_le t ⟨ht, hlc⟩ le_rfl

/-- **Global ≤ Local**: `elct(X, Δ; M) ≤ lct_p(X, Δ; M)` at every point `p : X`. -/
theorem extendedLogCanonicalThreshold_le_localLogCanonicalThreshold (p : X) :
    extendedLogCanonicalThreshold k K_X Δ M ≤ localLogCanonicalThreshold k p K_X Δ M :=
  iSup₂_le fun _ ht ↦ le_localLogCanonicalThreshold_of_isLogCanonicalAt k ht.1
    (ht.2.isLogCanonicalAt k p)

/-- Real-valued `logCanonicalThreshold` embeds below `localLogCanonicalThreshold`. -/
theorem ofReal_logCanonicalThreshold_le_localLogCanonicalThreshold (p : X)
    (hlc : IsLogCanonical k K_X Δ) (hM : 0 ≤ M) (hM_ne : M ≠ 0) :
    ENNReal.ofReal (logCanonicalThreshold k K_X Δ M) ≤ localLogCanonicalThreshold k p K_X Δ M :=
  (extendedLogCanonicalThreshold_eq_ofReal k hlc hM hM_ne).symm ▸
    extendedLogCanonicalThreshold_le_localLogCanonicalThreshold k p

/-- **Global ≤ Local across a linear system**: `glct(X, Δ; L) ≤ lct_p(X, Δ; D)` for `0 ≤ D ∼_ℝ L`.
-/
theorem globalLogCanonicalThreshold_le_localLogCanonicalThreshold (p : X)
    {D : SchemeRealWeilDivisor X} (hD : D ∈ effectiveLinearSystem L) :
    globalLogCanonicalThreshold k K_X Δ L ≤ localLogCanonicalThreshold k p K_X Δ D :=
  (globalLogCanonicalThreshold_le_of_mem k hD).trans
    (extendedLogCanonicalThreshold_le_localLogCanonicalThreshold k p)

/-- **Global-to-local infimum identity**: for effective `Δ` and effective `ℝ`-Cartier `M`,
`elct(X, Δ; M) = ⨅ p : X, lct_p(X, Δ; M)`. -/
theorem extendedLogCanonicalThreshold_eq_iInf_local (hΔ : 0 ≤ Δ) (hM : 0 ≤ M)
    (hRC_M : IsRCartier M) :
    extendedLogCanonicalThreshold k K_X Δ M =
      ⨅ p : X, localLogCanonicalThreshold k p K_X Δ M := by
  refine le_antisymm
    (le_iInf fun p ↦ extendedLogCanonicalThreshold_le_localLogCanonicalThreshold k p)
    (le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_)
  have ha_top : a ≠ ⊤ := ne_top_of_lt ha
  have hlc_all : ∀ p : X, IsLogCanonicalAt k p K_X (Δ + a.toReal • M) := fun p ↦ by
    have hap : a < localLogCanonicalThreshold k p K_X Δ M := lt_of_lt_of_le ha (iInf_le _ p)
    rw [localLogCanonicalThreshold_def, lt_iSup_iff] at hap
    obtain ⟨s, hs⟩ := hap; rw [lt_iSup_iff] at hs; obtain ⟨hs_mem, has⟩ := hs
    have hle_s : a.toReal ≤ s := by
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge (by
        rw [← ENNReal.ofReal_toReal ha_top]; exact ENNReal.ofReal_le_ofReal hgt.le) has
    have hsub : (Δ + s • M) - (Δ + a.toReal • M) = (s - a.toReal) • M := by rw [sub_smul]; abel
    exact hs_mem.2.of_le k (add_nonneg hΔ (smul_nonneg ENNReal.toReal_nonneg hM))
      (by rw [← sub_nonneg, hsub]; exact smul_nonneg (sub_nonneg.mpr hle_s) hM)
      (hsub ▸ hRC_M.smul _)
  rw [← ENNReal.ofReal_toReal ha_top]
  exact le_extendedLogCanonicalThreshold_of_isLogCanonical k ENNReal.toReal_nonneg
    ((isLogCanonical_iff_forall_isLogCanonicalAt k).mpr hlc_all)

/-- Positive scaling homogeneity of `localLogCanonicalThreshold` for every `r > 0`. -/
theorem localLogCanonicalThreshold_smul_pos {r : ℝ} (hr : 0 < r) :
    localLogCanonicalThreshold k p K_X Δ (r • M) =
      (ENNReal.ofReal r)⁻¹ * localLogCanonicalThreshold k p K_X Δ M := by
  rw [localLogCanonicalThreshold_def, localLogCanonicalThreshold_def]
  refine iSup₂_ofReal_mul_image hr fun t ↦ ?_
  simp only [mem_localLctAdmissibleSet_iff]
  exact ⟨fun ⟨ht0, hlc⟩ ↦ ⟨mul_nonneg hr.le ht0, by rwa [mul_comm, ← smul_smul]⟩,
    fun ⟨hrt0, hlc⟩ ↦ ⟨nonneg_of_mul_nonneg_right hrt0 hr, by rwa [smul_smul, mul_comm]⟩⟩

/-- Antitonicity of `localLogCanonicalThreshold` in the boundary for effective `M`. -/
theorem localLogCanonicalThreshold_antitone_boundary (hΔ₁ : 0 ≤ Δ₁) (hle : Δ₁ ≤ Δ₂)
    (hRC_sub : IsRCartier (Δ₂ - Δ₁)) (hM : 0 ≤ M) :
    localLogCanonicalThreshold k p K_X Δ₂ M ≤ localLogCanonicalThreshold k p K_X Δ₁ M :=
  iSup₂_le fun _ ht ↦ le_localLogCanonicalThreshold_of_isLogCanonicalAt k ht.1
    (ht.2.of_le k (add_nonneg hΔ₁ (smul_nonneg ht.1 hM)) (add_le_add hle le_rfl)
      (by rwa [show (Δ₂ + _ • M) - (Δ₁ + _ • M) = Δ₂ - Δ₁ by abel]))

/-- **Sharp Multiplicity–Discrepancy Lower Bound**: if `(X, Δ)` is lc at `p`, `M` is effective
`ℝ`-Cartier, `m > 0`, and `ord_E(M) ≤ m · A_{(X, Δ)}(E)` for every divisor `E` centered over `p`,
then `1 / m ≤ lct_p(X, Δ; M)`. -/
theorem inv_le_localLogCanonicalThreshold_of_pullback_le
    (hlc : IsLogCanonicalAt k p K_X Δ) (hM : 0 ≤ M) (hRC_M : IsRCartier M)
    {m : ℝ} (hm : 0 < m)
    (hbound : ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
      [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
      [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
      IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
        f (y : Y) ⤳ p →
          pullbackRCartier f M hRC_M y ≤ m * logDiscrepancy f K_X Δ (hlc.isRCartier k) K_Y y) :
    ENNReal.ofReal (1 / m) ≤ localLogCanonicalThreshold k p K_X Δ M := by
  have ht0 : 0 ≤ (1 / m : ℝ) := by positivity
  refine le_localLogCanonicalThreshold_of_isLogCanonicalAt k ht0 ?_
  have hRC_Δ := hlc.isRCartier k
  have hRC' : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + (Δ + (1 / m) • M)) := by
    rw [← add_assoc]; exact hRC_Δ.add (hRC_M.smul _)
  refine ⟨hlc.1, add_nonneg hlc.2.1 (smul_nonneg ht0 hM), hRC',
    fun Y _ _ _ _ _ f _ _ K_Y hc y hyp ↦ ?_⟩
  rw [logDiscrepancy_add_smul f K_X Δ M (1 / m) hRC_Δ hRC_M hRC' K_Y y]
  have h1 : (1 / m) * pullbackRCartier f M hRC_M y ≤ logDiscrepancy f K_X Δ hRC_Δ K_Y y := by
    rw [one_div, inv_mul_le_iff₀ hm]; exact hbound Y f K_Y hc y hyp
  linarith

/-- **Smooth / canonical-discrepancy multiplicity lower bound**: `A_{(X, Δ)}(E) ≥ 1` and
`ord_E(M) ≤ m` (`m > 0`) over `p` imply `1 / m ≤ lct_p(X, Δ; M)`. -/
theorem inv_le_localLogCanonicalThreshold_of_one_le_logDiscrepancy
    (hlc : IsLogCanonicalAt k p K_X Δ) (hM : 0 ≤ M) (hRC_M : IsRCartier M)
    {m : ℝ} (hm : 0 < m)
    (hdiscr : ForallLocalLogDiscrepancy k p K_X Δ (hlc.isRCartier k) (1 ≤ ·))
    (hord : ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
      [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
      [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
      IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
        f (y : Y) ⤳ p → pullbackRCartier f M hRC_M y ≤ m) :
    ENNReal.ofReal (1 / m) ≤ localLogCanonicalThreshold k p K_X Δ M :=
  inv_le_localLogCanonicalThreshold_of_pullback_le k hlc hM hRC_M hm
    fun Y _ _ _ _ _ f _ _ K_Y hc y hyp ↦
      (hord Y f K_Y hc y hyp).trans (by nlinarith [hdiscr Y f K_Y hc y hyp])

/-- **Ratio form**: `A_{(X, Δ)}(E) > 0` and `ord_E(M) / A_{(X, Δ)}(E) ≤ m` (`m > 0`) over `p`
imply `1 / m ≤ lct_p(X, Δ; M)`. -/
theorem inv_le_localLogCanonicalThreshold_of_div_le
    (hlc : IsLogCanonicalAt k p K_X Δ) (hM : 0 ≤ M) (hRC_M : IsRCartier M)
    {m : ℝ} (hm : 0 < m)
    (hdiscr : ForallLocalLogDiscrepancy k p K_X Δ (hlc.isRCartier k) (0 < ·))
    (hratio : ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
      [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
      [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
      IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
        f (y : Y) ⤳ p →
          pullbackRCartier f M hRC_M y / logDiscrepancy f K_X Δ (hlc.isRCartier k) K_Y y ≤ m) :
    ENNReal.ofReal (1 / m) ≤ localLogCanonicalThreshold k p K_X Δ M :=
  inv_le_localLogCanonicalThreshold_of_pullback_le k hlc hM hRC_M hm
    fun Y _ _ _ _ _ f _ _ K_Y hc y hyp ↦
      (div_le_iff₀ (hdiscr Y f K_Y hc y hyp)).mp (hratio Y f K_Y hc y hyp)

/-- **Zero-multiplicity (`m = 0`) regime**: `ord_E(M) ≤ 0` over `p` implies `lct_p(X, Δ; M) = ⊤`. -/
theorem localLogCanonicalThreshold_eq_top_of_pullback_nonpos
    (hlc : IsLogCanonicalAt k p K_X Δ) (hM : 0 ≤ M) (hRC_M : IsRCartier M)
    (hord : ∀ (Y : Scheme.{u}) [Scheme.Over Y (Spec (.of k))] [IsIntegral Y] [IsNormalScheme Y]
      [IsNoetherian Y] [LocallyOfFiniteType (Y ↘ Spec (.of k))] (f : Y ⟶ X)
      [f.IsOver (Spec (.of k))] [IsModification f] (K_Y : SchemeWeilDivisor Y),
      IsCompatibleCanonicalDivisor k f K_X K_Y → ∀ y : CodimensionOnePoint Y,
        f (y : Y) ⤳ p → pullbackRCartier f M hRC_M y ≤ 0) :
    localLogCanonicalThreshold k p K_X Δ M = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun a ha ↦ ?_)
  set t : ℝ := a.toReal + 1; have ht0 : 0 ≤ t := by positivity
  have hRC_Δ := hlc.isRCartier k
  have hRC' : IsRCartier (WeilDivisor.toRealWeilDivisor K_X + (Δ + t • M)) := by
    rw [← add_assoc]; exact hRC_Δ.add (hRC_M.smul t)
  have hlc_t : IsLogCanonicalAt k p K_X (Δ + t • M) :=
    ⟨hlc.1, add_nonneg hlc.2.1 (smul_nonneg ht0 hM), hRC',
      fun Y _ _ _ _ _ f _ _ K_Y hc y hyp ↦ by
        rw [logDiscrepancy_add_smul f K_X Δ M t hRC_Δ hRC_M hRC' K_Y y]
        nlinarith [hlc.2.2.choose_spec Y f K_Y hc y hyp, hord Y f K_Y hc y hyp]⟩
  refine lt_of_lt_of_le ?_ (le_localLogCanonicalThreshold_of_isLogCanonicalAt k ht0 hlc_t)
  rw [← ENNReal.ofReal_toReal ha.ne]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one a.toReal)

/-- On any pair lc at `p`, `localLogCanonicalThreshold k p K_X Δ 0 = ⊤`. -/
theorem localLogCanonicalThreshold_zero (hlc : IsLogCanonicalAt k p K_X Δ) :
    localLogCanonicalThreshold k p K_X Δ 0 = ⊤ :=
  localLogCanonicalThreshold_eq_top_of_pullback_nonpos k hlc le_rfl isRCartier_zero
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ by rw [pullbackRCartier_zero]; exact le_rfl

private lemma pullbackRCartier_apply_of_isOpenImmersion {Z W : Scheme.{u}}
    [IsIntegral Z] [IsNoetherian Z] [IsIntegral W] [IsNormalScheme W] [IsNoetherian W]
    (j : Z ⟶ W) [IsOpenImmersion j] [IsDominant j]
    {D : SchemeRealWeilDivisor W} (hD : IsRCartier D) (z : CodimensionOnePoint Z) :
    pullbackRCartier j D hD z = D ⟨j z.1, (coheight_eq_of_isOpenImmersion j).trans z.2⟩ := by
  obtain ⟨C, hC⟩ := hD; rw [pullbackRCartier_eq_of_eq j ⟨C, hC⟩ hC, ← hC]; clear hC
  induction C using TensorProduct.inductionOn with
  | tmul r C₀ =>
    have hcart : (Scheme.CartierDivisor.pullback j C₀).toWeilDivisor z =
        C₀.toWeilDivisor ⟨j z.1, (coheight_eq_of_isOpenImmersion j).trans z.2⟩ := by
      obtain ⟨g, hg⟩ := C₀.exists_isLocalEquationAt (j z.1)
      obtain ⟨U, hzU, hU⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp hg
      obtain ⟨V, hzV, hV⟩ := Scheme.CartierDivisor.isLocalEquationAt_iff.mp (hg.pullback j)
      have : Nonempty U := ⟨⟨j z.1, hzU⟩⟩; have : Nonempty V := ⟨⟨z.1, hzV⟩⟩
      change WeilDivisor.coeff _ z = WeilDivisor.coeff _ _
      rw [Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ z hzV _ hV,
        Scheme.CartierDivisor.coeff_toWeilDivisor_eq_ord _ _ hzU _ hU]
      exact Scheme.ord_functionFieldMap j (g : W.functionField) z.1
    rw [Scheme.RealCartierDivisor.pullback_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul,
      Scheme.RealCartierDivisor.toSchemeRealWeilDivisor_tmul, Finsupp.coe_smul, Finsupp.coe_smul,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, WeilDivisor.toRealWeilDivisor_apply,
      WeilDivisor.toRealWeilDivisor_apply, hcart]
  | add C₁ C₂ h₁ h₂ => simp only [map_add, Finsupp.coe_add, Pi.add_apply, h₁, h₂]

private lemma pullbackRCartier_congr_hom {Z W : Scheme.{u}}
    [IsIntegral Z] [IsNoetherian Z] [IsIntegral W] [IsNoetherian W]
    {f₁ f₂ : Z ⟶ W} [IsDominant f₁] [IsDominant f₂] (h : f₁ = f₂)
    (D : SchemeRealWeilDivisor W) (hD : IsRCartier D) :
    pullbackRCartier f₁ D hD = pullbackRCartier f₂ D hD := by subst h; rfl

/-- **Off-support regime (`p ∉ Supp(M)`)**: if `(X, Δ)` is lc at `p`, `M` is effective `ℝ`-Cartier,
and `p ∉ ⋃_{M x ≠ 0} closure {x}`, then `lct_p(X, Δ; M) = ⊤`. -/
theorem localLogCanonicalThreshold_eq_top_of_notMem_support
    (hlc : IsLogCanonicalAt k p K_X Δ) (hM : 0 ≤ M) (hRC_M : IsRCartier M)
    (hp : ∀ x : CodimensionOnePoint X, M x ≠ 0 → ¬ ((x : X) ⤳ p)) :
    localLogCanonicalThreshold k p K_X Δ M = ⊤ := by
  refine localLogCanonicalThreshold_eq_top_of_pullback_nonpos k hlc hM hRC_M
    fun Y _ _ _ _ _ f _ _ K_Y _ y hyp ↦ ?_
  let U : X.Opens := ⟨(⋃ x ∈ M.support, closure {(x : X)})ᶜ,
    (M.support.finite_toSet.isClosed_biUnion fun x _ ↦ isClosed_closure).isOpen_compl⟩
  have hpU : p ∈ U := fun hmem ↦ by
    simp only [Set.mem_iUnion] at hmem; obtain ⟨x, hx, hcl⟩ := hmem
    exact hp x (Finsupp.mem_support_iff.mp hx) (specializes_iff_mem_closure.mpr hcl)
  have hyV : (y : Y) ∈ f ⁻¹ᵁ U := hyp.mem_open U.isOpen hpU
  let V : Y.Opens := f ⁻¹ᵁ U
  have : Nonempty U := ⟨⟨p, hpU⟩⟩; have : Nonempty V := ⟨⟨y.1, hyV⟩⟩
  have : IsIntegral U.toScheme := isIntegral_of_isOpenImmersion U.ι
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have : IsDominant U.ι := ⟨U.ι.isOpenEmbedding.isOpen_range.dense ⟨p, ⟨⟨p, hpU⟩, rfl⟩⟩⟩
  have : IsDominant V.ι := ⟨V.ι.isOpenEmbedding.isOpen_range.dense ⟨y.1, ⟨⟨y.1, hyV⟩, rfl⟩⟩⟩
  let fU : V.toScheme ⟶ U.toScheme := f ∣_ U
  have : IsDominant (fU ≫ U.ι) := by rw [morphismRestrict_ι]; infer_instance
  have : IsDominant fU := IsDominant.of_comp_of_isOpenImmersion fU U.ι
  have hMU : pullbackRCartier U.ι M hRC_M = 0 := by
    ext u; rw [pullbackRCartier_apply_of_isOpenImmersion U.ι hRC_M u]
    change M ⟨U.ι u.1, _⟩ = 0; by_contra hne
    exact u.1.2 (Set.mem_biUnion (Finsupp.mem_support_iff.mpr hne)
      (subset_closure (Set.mem_singleton (U.ι u.1))))
  have hcomp : pullbackRCartier V.ι (pullbackRCartier f M hRC_M)
      (isRCartier_pullbackRCartier f M hRC_M) = 0 := by
    rw [← pullbackRCartier_comp V.ι f M hRC_M,
      pullbackRCartier_congr_hom (morphismRestrict_ι f U).symm M hRC_M,
      pullbackRCartier_comp fU U.ι M hRC_M]
    have hzero : pullbackRCartier fU (pullbackRCartier U.ι M hRC_M)
        (isRCartier_pullbackRCartier U.ι M hRC_M) = pullbackRCartier fU 0 isRCartier_zero := by
      congr! 1
    rw [hzero, pullbackRCartier_zero]
  let yV : V.toScheme := ⟨y.1, hyV⟩
  have hy'_coht : Order.coheight yV = 1 :=
    (coheight_eq_of_isOpenImmersion V.ι (x := yV)).symm.trans y.2
  have heval := congrArg (fun D : SchemeRealWeilDivisor V.toScheme ↦ D ⟨yV, hy'_coht⟩) hcomp
  rw [pullbackRCartier_apply_of_isOpenImmersion V.ι (isRCartier_pullbackRCartier f M hRC_M)
    ⟨yV, hy'_coht⟩] at heval
  exact (show pullbackRCartier f M hRC_M y = 0 from heval).le
end LocalLct
end SchemeWeilDivisor

/-! ### Part 4: Witnesses and Sharpness (under standard Lean axioms) Counterexamples on `ℙ¹_k` and
`ℙ¹_ℚ` -/
section ProjectiveLineWitnesses
open SchemeWeilDivisor SchemeRealWeilDivisor

private lemma toRealWeilDivisor_ofPoint_p1 {P : Type*} (x : P) :
    WeilDivisor.toRealWeilDivisor (WeilDivisor.ofPoint x) = Finsupp.single x (1 : ℝ) := by
  rw [WeilDivisor.toRealWeilDivisor_def, AddMonoidHom.comp_apply,
    WeilDivisor.toRatWeilDivisor_ofPoint]
  exact (RatWeilDivisor.toRealWeilDivisor_single x 1).trans (by simp)

private def p1RealDeg (k : Type u) [Field k] :
    SchemeRealWeilDivisor (projectiveLine k) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun x : CodimensionOnePoint (projectiveLine k) ↦
    (SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
      (WeilDivisor.ofPoint x) : ℝ)

private lemma p1RealDeg_eq_of_isRLinearEquiv (k : Type u) [Field k]
    {D₁ D₂ : SchemeRealWeilDivisor (projectiveLine k)} (h : IsRLinearEquiv D₁ D₂) :
    p1RealDeg k D₁ = p1RealDeg k D₂ := by
  have htoReal : ∀ D : SchemeWeilDivisor (projectiveLine k),
      p1RealDeg k (WeilDivisor.toRealWeilDivisor D) =
        (SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k)) D : ℝ) := fun D ↦ by
    induction D using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h₁ h₂ => simp [map_add, h₁, h₂]
    | single x n =>
      rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, map_zsmul, zsmul_eq_mul,
        zsmul_eq_mul, toRealWeilDivisor_ofPoint_p1, p1RealDeg, Finsupp.linearCombination_single,
        one_smul]; push_cast; rfl
  suffices h0 : p1RealDeg k (D₁ - D₂) = 0 by rw [map_sub, sub_eq_zero] at h0; exact h0
  refine Submodule.span_induction (p := fun z _ ↦ p1RealDeg k z = 0) ?_ (map_zero _)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun r _ _ hx ↦ by rw [map_smul, hx, smul_zero]) h
  rintro _ ⟨g, rfl⟩
  rw [htoReal, ← Scheme.CartierDivisor.toWeilDivisor_principalCartierDivisor g]
  have he := (Scheme.CartierDivisor.eulerDegree_toLineBundleClass (k := k)
    (Scheme.IsCurveOver.coheight_le_one (k := k))
    (Scheme.principalCartierDivisorAddHom (projectiveLine k) g)).symm
  rw [Scheme.principalCartierDivisorAddHom_apply,
    Scheme.CartierDivisor.toLineBundleClass_principalCartierDivisor,
    LineBundleClass.eulerDegree_one, Scheme.CartierDivisor.relativeDegree_apply] at he
  exact_mod_cast he

private lemma coeff_le_p1RealDeg (k : Type u) [Field k]
    {D : SchemeRealWeilDivisor (projectiveLine k)} (hD : 0 ≤ D)
    (x : CodimensionOnePoint (projectiveLine k)) : D x ≤ p1RealDeg k D := by
  classical
  have hdeg_ge : ∀ z : CodimensionOnePoint (projectiveLine k),
      (1 : ℝ) ≤ (SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
        (WeilDivisor.ofPoint z) : ℝ) := fun z ↦ by
    rw [SchemeWeilDivisor.relativeDegree_ofPoint]
    exact_mod_cast (by
      simpa [Scheme.toPlace_degree_eq_residueDegree] using
        Place.one_le_degree_of_isFunctionField ((projectiveLine k).toPlace (k := k) (z : _))
          (Scheme.IsCurveOver.isFunctionField (k := k)) :
      1 ≤ (projectiveLine k ↘ Spec (.of k)).residueDegree (z : projectiveLine k))
  have hnonneg : ∀ z : CodimensionOnePoint (projectiveLine k),
      0 ≤ D z * (SchemeWeilDivisor.relativeDegree (projectiveLine k ↘ Spec (.of k))
        (WeilDivisor.ofPoint z) : ℝ) := fun z ↦ mul_nonneg (hD z) (zero_le_one.trans (hdeg_ge z))
  by_cases hx : x ∈ D.support
  · rw [p1RealDeg, Finsupp.linearCombination_apply, Finsupp.sum]
    exact (by simpa using mul_le_mul_of_nonneg_left (hdeg_ge x) (hD x) : D x ≤ _).trans
      (Finset.single_le_sum (fun z _ ↦ hnonneg z) hx)
  · rw [Finsupp.notMem_support_iff.mp hx, p1RealDeg, Finsupp.linearCombination_apply, Finsupp.sum]
    exact Finset.sum_nonneg fun z _ ↦ hnonneg z

/-- Exact global log canonical threshold on `ℙ¹_k`: `glct(ℙ¹_k, 0; [∞]) = 1`. -/
theorem globalLogCanonicalThreshold_projectiveLine_inf_eq_one (k : Type u) [Field k] :
    globalLogCanonicalThreshold k (projectiveLineCanonicalDivisor k) 0
      (Finsupp.single (projectiveLineInfinityCodimOne k) 1) = 1 := by
  let p := projectiveLineInfinityCodimOne k
  let L : SchemeRealWeilDivisor (projectiveLine k) := Finsupp.single p 1
  have hres : (projectiveLine k ↘ Spec (.of k)).residueDegree (p : projectiveLine k) = 1 := by
    have h1 := Scheme.toPlace_degree_eq_residueDegree (k := k) (x := (p : projectiveLine k))
    have h2 := projectiveLineCodimOneEquivPlace_degree k p
    rw [projectiveLineCodimOneEquivPlace_infinity, Place.degree_infty] at h2; omega
  have hL_deg : p1RealDeg k L = 1 := by
    rw [show L = Finsupp.single p 1 from rfl, p1RealDeg, Finsupp.linearCombination_single, one_smul,
      SchemeWeilDivisor.relativeDegree_ofPoint, hres]; norm_num
  apply le_antisymm
  · have hM_ne : L ≠ 0 := fun h ↦ by
      have := congrArg (fun D : SchemeRealWeilDivisor (projectiveLine k) ↦ D p) h; simp [L] at this
    calc globalLogCanonicalThreshold k (projectiveLineCanonicalDivisor k) 0 L
        ≤ extendedLogCanonicalThreshold k (projectiveLineCanonicalDivisor k) 0 L :=
          globalLogCanonicalThreshold_le_of_mem k
            ⟨Finsupp.single_nonneg.mpr zero_le_one, IsRLinearEquiv.refl L⟩
      _ = ENNReal.ofReal (logCanonicalThreshold k (projectiveLineCanonicalDivisor k) 0 L) :=
          extendedLogCanonicalThreshold_eq_ofReal k
            (isTerminal_projectiveLine k).isCanonical.isLogCanonical
            (Finsupp.single_nonneg.mpr zero_le_one) hM_ne
      _ = 1 := by rw [logCanonicalThreshold_projectiveLine_inf_eq_one k, ENNReal.ofReal_one]
  · refine le_globalLogCanonicalThreshold_of_forall k fun D hD ↦ ?_
    rw [← ENNReal.ofReal_one]
    refine le_extendedLogCanonicalThreshold_of_isLogCanonical k zero_le_one ?_
    rw [zero_add, one_smul]
    refine isEpsLogCanonical_projectiveLine_of_forall_le k hD.1 fun x ↦ ?_
    rw [sub_zero, ← hL_deg, ← p1RealDeg_eq_of_isRLinearEquiv k hD.2]
    exact coeff_le_p1RealDeg k hD.1 x

/-- Exact Tian `α`-invariant of `ℙ¹_k`: `glct(ℙ¹_k, 0; -K_{ℙ¹_k}) = 1 / 2`. -/
theorem globalLogCanonicalThreshold_projectiveLine_anticanonical_eq_half (k : Type u) [Field k] :
    globalLogCanonicalThreshold k (projectiveLineCanonicalDivisor k) 0
      (-WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k)) = 2⁻¹ := by
  have hnegK : -WeilDivisor.toRealWeilDivisor (projectiveLineCanonicalDivisor k) =
      (2 : ℝ) • Finsupp.single (projectiveLineInfinityCodimOne k) (1 : ℝ) := by
    rw [projectiveLineCanonicalDivisor_def, map_zsmul, toRealWeilDivisor_ofPoint_p1]
    ext x; simp only [Finsupp.coe_neg, Finsupp.coe_smul, Pi.neg_apply, Pi.smul_apply,
      zsmul_eq_mul, smul_eq_mul]; norm_num
  rw [hnegK, globalLogCanonicalThreshold_smul_pos k (by norm_num : (0 : ℝ) < 2),
    globalLogCanonicalThreshold_projectiveLine_inf_eq_one k, mul_one, ENNReal.ofReal_ofNat]

private lemma codimOne_specializes_iff_eq_p1 (k : Type u) [Field k]
    {x q : CodimensionOnePoint (projectiveLine k)} :
    (x : projectiveLine k) ⤳ (q : projectiveLine k) ↔ x = q := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ h ▸ specializes_rfl⟩
  by_contra hne
  have hlt : (q : projectiveLine k) < (x : projectiveLine k) :=
    ⟨h, fun hqx ↦ hne (h.antisymm hqx).eq⟩
  have hcoht := Order.coheight_strictAnti hlt (by rw [x.2]; decide)
  rw [x.2, q.2] at hcoht; exact lt_irrefl _ hcoht

private lemma isLogCanonicalAt_projectiveLine_iff (k : Type u) [Field k]
    (q : CodimensionOnePoint (projectiveLine k)) {Δ : SchemeRealWeilDivisor (projectiveLine k)}
    (hΔ : 0 ≤ Δ) :
    IsLogCanonicalAt k (q : projectiveLine k) (projectiveLineCanonicalDivisor k) Δ ↔ Δ q ≤ 1 := by
  refine ⟨fun h ↦ ?_, fun hq1 ↦ ⟨isCanonicalDivisor_projectiveLineCanonicalDivisor k, hΔ,
    (isQFactorial_projectiveLine k).isRCartier _, fun Y _ _ _ _ _ f _ _ K_Y hc y hyq ↦ ?_⟩⟩
  · have h1 := h.2.2.choose_spec (projectiveLine k) (𝟙 (projectiveLine k))
      (projectiveLineCanonicalDivisor k)
      (IsCompatibleCanonicalDivisor.refl k (isCanonicalDivisor_projectiveLineCanonicalDivisor k))
      q specializes_rfl
    rw [logDiscrepancy_id] at h1; linarith
  · have : IsIso f := isIso_of_isModification_projectiveLine k f
    obtain ⟨x, hfx, hdiscr⟩ := logDiscrepancy_of_notMem_exceptionalLocus k f hc
      ((isQFactorial_projectiveLine k).isRCartier _)
      (by rw [f.exceptionalLocus_eq_empty_of_isIso]; simp)
    have hxq : x = q := (codimOne_specializes_iff_eq_p1 k).mp (hfx ▸ hyq)
    rw [hdiscr, hxq]; linarith

/-- Exact local LCT on `ℙ¹_k` at a closed point `q`: `lct_q(ℙ¹_k, Δ; M) = (1 - Δ q) / M q`. -/
theorem localLogCanonicalThreshold_projectiveLine_eq_of_pos (k : Type u) [Field k]
    (q : CodimensionOnePoint (projectiveLine k))
    {Δ M : SchemeRealWeilDivisor (projectiveLine k)} (hΔ : 0 ≤ Δ) (hΔq : Δ q ≤ 1)
    (hM : 0 ≤ M) (hMq : 0 < M q) :
    localLogCanonicalThreshold k (q : projectiveLine k) (projectiveLineCanonicalDivisor k) Δ M =
      ENNReal.ofReal ((1 - Δ q) / M q) := by
  refine le_antisymm (iSup₂_le fun _ ht ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · have hle := (isLogCanonicalAt_projectiveLine_iff k q
      (add_nonneg hΔ (smul_nonneg ht.1 hM))).mp ht.2
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hle
    rw [le_div_iff₀ hMq]; linarith
  · have ht0 : 0 ≤ (1 - Δ q) / M q := div_nonneg (sub_nonneg.mpr hΔq) hMq.le
    refine le_localLogCanonicalThreshold_of_isLogCanonicalAt k ht0
      ((isLogCanonicalAt_projectiveLine_iff k q (add_nonneg hΔ (smul_nonneg ht0 hM))).mpr ?_)
    rw [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ hMq.ne']
    linarith

/-- **Sharpness Counterexample (a) — local `lct_p` cannot bound global `lct`**: on `ℙ¹_ℚ` with
`D = [0] + 2[∞]`, `lct_{[0]}(ℙ¹_ℚ, 0; D) = 1` while `elct(ℙ¹_ℚ, 0; D) = 1/2 < 1`. -/
theorem localLogCanonicalThreshold_projectiveLine_sharpness_global_lt_local :
    let p₀ := projectiveLineZeroCodimOne ℚ
    let pinf := projectiveLineInfinityCodimOne ℚ
    let D : SchemeRealWeilDivisor (projectiveLine ℚ) :=
      Finsupp.single p₀ 1 + Finsupp.single pinf 2
    localLogCanonicalThreshold ℚ (p₀ : projectiveLine ℚ)
        (projectiveLineCanonicalDivisor ℚ) 0 D = 1 ∧
      extendedLogCanonicalThreshold ℚ (projectiveLineCanonicalDivisor ℚ) 0 D = 2⁻¹ ∧
      extendedLogCanonicalThreshold ℚ (projectiveLineCanonicalDivisor ℚ) 0 D <
        localLogCanonicalThreshold ℚ (p₀ : projectiveLine ℚ)
          (projectiveLineCanonicalDivisor ℚ) 0 D := by
  dsimp only
  let p₀ := projectiveLineZeroCodimOne ℚ; let pinf := projectiveLineInfinityCodimOne ℚ
  have hne : p₀ ≠ pinf := projectiveLineZeroCodimOne_ne_infinity ℚ
  let D : SchemeRealWeilDivisor (projectiveLine ℚ) := Finsupp.single p₀ 1 + Finsupp.single pinf 2
  have hD0 : 0 ≤ D :=
    add_nonneg (Finsupp.single_nonneg.mpr zero_le_one) (Finsupp.single_nonneg.mpr (by norm_num))
  have hDp₀ : D p₀ = 1 := by simp [D, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne]
  have hDpinf : D pinf = 2 := by simp [D, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm]
  have hloc₀ : localLogCanonicalThreshold ℚ (p₀ : projectiveLine ℚ)
      (projectiveLineCanonicalDivisor ℚ) 0 D = 1 := by
    rw [localLogCanonicalThreshold_projectiveLine_eq_of_pos ℚ p₀ le_rfl (by simp) hD0
      (by linarith : 0 < D p₀), hDp₀]; simp
  have hglob : extendedLogCanonicalThreshold ℚ (projectiveLineCanonicalDivisor ℚ) 0 D = 2⁻¹ := by
    refine le_antisymm ((extendedLogCanonicalThreshold_le_localLogCanonicalThreshold ℚ
      (pinf : projectiveLine ℚ)).trans ?_) ?_
    · rw [localLogCanonicalThreshold_projectiveLine_eq_of_pos ℚ pinf le_rfl (by simp) hD0
        (by linarith : 0 < D pinf), hDpinf]
      simp [ENNReal.ofReal_inv_of_pos]
    · rw [show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹ : ℝ) by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]]
      refine le_extendedLogCanonicalThreshold_of_isLogCanonical ℚ (by norm_num) ?_
      rw [zero_add]
      refine isEpsLogCanonical_projectiveLine_of_forall_le ℚ (smul_nonneg (by norm_num) hD0)
        fun x ↦ ?_
      rw [sub_zero, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hx0 : x = p₀
      · subst hx0; rw [hDp₀]; norm_num
      · by_cases hxinf : x = pinf
        · subst hxinf; rw [hDpinf]; norm_num
        · simp [D, Finsupp.single_eq_of_ne hx0, Finsupp.single_eq_of_ne hxinf]
  exact ⟨hloc₀, hglob, by rw [hloc₀, hglob]; exact ENNReal.inv_lt_one.mpr (by norm_num)⟩

/-- **Sharpness Counterexample (b) — smoothness / `A_X(E) ≥ 1` is needed**: on `ℙ¹_ℚ`, the klt
pair `(ℙ¹_ℚ, (1/2)[∞])` has log discrepancy `1/2 < 1` at `[∞]`, and `M = [∞]` satisfies
`ord_E(M) ≤ 1`, yet `lct_{[∞]}(ℙ¹_ℚ, (1/2)[∞]; [∞]) = 1/2 < 1`. -/
theorem localLogCanonicalThreshold_projectiveLine_sharpness_klt_discrepancy :
    let pinf := projectiveLineInfinityCodimOne ℚ
    let Δ : SchemeRealWeilDivisor (projectiveLine ℚ) := Finsupp.single pinf (2⁻¹ : ℝ)
    let M : SchemeRealWeilDivisor (projectiveLine ℚ) := Finsupp.single pinf 1
    IsKlt ℚ (projectiveLineCanonicalDivisor ℚ) Δ ∧
      localLogCanonicalThreshold ℚ (pinf : projectiveLine ℚ)
        (projectiveLineCanonicalDivisor ℚ) Δ M = 2⁻¹ ∧
      localLogCanonicalThreshold ℚ (pinf : projectiveLine ℚ)
        (projectiveLineCanonicalDivisor ℚ) Δ M < 1 := by
  dsimp only
  let pinf := projectiveLineInfinityCodimOne ℚ
  let Δ : SchemeRealWeilDivisor (projectiveLine ℚ) := Finsupp.single pinf (2⁻¹ : ℝ)
  let M : SchemeRealWeilDivisor (projectiveLine ℚ) := Finsupp.single pinf 1
  have hΔ0 : 0 ≤ Δ := Finsupp.single_nonneg.mpr (by norm_num)
  have hklt : IsKlt ℚ (projectiveLineCanonicalDivisor ℚ) Δ :=
    isKlt_projectiveLine_of_forall_lt ℚ hΔ0 fun x ↦ by
      by_cases hx : x = pinf
      · subst hx; simp [Δ]; norm_num
      · simp [Δ, Finsupp.single_eq_of_ne hx]
  have hloc : localLogCanonicalThreshold ℚ (pinf : projectiveLine ℚ)
      (projectiveLineCanonicalDivisor ℚ) Δ M = 2⁻¹ := by
    rw [localLogCanonicalThreshold_projectiveLine_eq_of_pos ℚ pinf hΔ0 (by simp [Δ]; norm_num)
      (Finsupp.single_nonneg.mpr zero_le_one) (by simp)]
    simp only [Δ, Finsupp.single_eq_same]
    rw [show (1 - (2⁻¹ : ℝ)) / 1 = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
  exact ⟨hklt, hloc, hloc ▸ ENNReal.inv_lt_one.mpr (by norm_num)⟩

/-- **Sharpness Counterexample (c) — `p ∈ Supp(D)` / `m > 0` guard is needed**: on `ℙ¹_ℚ`,
`M = [∞] ≠ 0` has `lct_{[0]}(ℙ¹_ℚ, 0; [∞]) = ⊤` while `elct(ℙ¹_ℚ, 0; 0) = ⊤` and
`logCanonicalThreshold ℚ K 0 0 = 0`. -/
theorem localLogCanonicalThreshold_projectiveLine_sharpness_notMem_support :
    let p₀ := projectiveLineZeroCodimOne ℚ
    let pinf := projectiveLineInfinityCodimOne ℚ
    let M : SchemeRealWeilDivisor (projectiveLine ℚ) := Finsupp.single pinf 1
    M ≠ 0 ∧
      localLogCanonicalThreshold ℚ (p₀ : projectiveLine ℚ)
        (projectiveLineCanonicalDivisor ℚ) 0 M = ⊤ ∧
      extendedLogCanonicalThreshold ℚ (projectiveLineCanonicalDivisor ℚ) 0 0 = ⊤ ∧
      logCanonicalThreshold ℚ (projectiveLineCanonicalDivisor ℚ) 0 0 = 0 := by
  dsimp only
  let p₀ := projectiveLineZeroCodimOne ℚ; let pinf := projectiveLineInfinityCodimOne ℚ
  let M : SchemeRealWeilDivisor (projectiveLine ℚ) := Finsupp.single pinf 1
  have hM_ne : M ≠ 0 := fun h ↦ by
    have := congrArg (fun D : SchemeRealWeilDivisor (projectiveLine ℚ) ↦ D pinf) h
    simp [M] at this
  have hlc0 : IsLogCanonical ℚ (projectiveLineCanonicalDivisor ℚ) 0 :=
    (isTerminal_projectiveLine ℚ).isCanonical.isLogCanonical
  have hloc_top : localLogCanonicalThreshold ℚ (p₀ : projectiveLine ℚ)
      (projectiveLineCanonicalDivisor ℚ) 0 M = ⊤ :=
    localLogCanonicalThreshold_eq_top_of_notMem_support ℚ (hlc0.isLogCanonicalAt ℚ _)
      (Finsupp.single_nonneg.mpr zero_le_one) ((isQFactorial_projectiveLine ℚ).isRCartier M)
      fun x hx hsp ↦ by
        have hxp : x = pinf := by by_contra h; exact hx (Finsupp.single_eq_of_ne h)
        subst hxp
        exact projectiveLineZeroCodimOne_ne_infinity ℚ
          ((codimOne_specializes_iff_eq_p1 ℚ).mp hsp).symm
  have hreal_zero : logCanonicalThreshold ℚ (projectiveLineCanonicalDivisor ℚ) 0 0 = 0 := by
    rw [logCanonicalThreshold_def]
    refine Real.sSup_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
    linarith [hB (⟨by positivity, by simpa using hlc0⟩ :
      max B 0 + 1 ∈ lctAdmissibleSet ℚ (projectiveLineCanonicalDivisor ℚ) 0 0), le_max_left B 0]
  exact ⟨hM_ne, hloc_top, extendedLogCanonicalThreshold_zero ℚ hlc0, hreal_zero⟩
end ProjectiveLineWitnesses
end
end TauCeti.AlgebraicGeometry

/-! ### Part 5: standard Lean axioms Akizuki–Nakano Unobstructedness for Smooth Projective Fano
Varieties -/
namespace AlgebraicGeometry
section FanoAkizukiNakanoUnobstructed

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology cohomologyFunctor)

private lemma subsingleton_cohomology_of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N)
    (q : ℕ) (h : Subsingleton (Cohomology N q)) : Subsingleton (Cohomology M q) :=
  ((cohomologyFunctor X q).mapIso e).addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.mpr h

variable (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))] (d : ℕ)
  [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] [X.IsProjectiveOver k]

/-- **standard Lean axioms Akizuki–Nakano vanishing for smooth projective Fano varieties**: in
characteristic
zero, ample `α_{X/k} = [ω_{X/k}^∨]` implies `H^q(X, Ω^{d-1}_{X/k} ⊗ ω_{X/k}^∨) = 0` for `q ≥ 2`. -/
theorem subsingleton_cohomology_exteriorDifferentials_pred_tensor_anticanonical
    (hFano :
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      (anticanonicalClass k X).IsAmple)
    {q : ℕ} (hq : 2 ≤ q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Subsingleton (Cohomology (X.exteriorDifferentials k (d - 1) ⊗
      (anticanonicalSheaf k X).obj) q) := by
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  have hAnti : (anticanonicalSheaf k X).IsAmple := by
    rw [InvertibleSheaf.isAmple_iff, mk_anticanonicalSheaf]; exact hFano
  exact akizuki_nakano_vanishing_ample k X d (anticanonicalSheaf k X) hAnti (p := d - 1) (by omega)

/-- **Akizuki–Nakano vanishing for `Scheme.IsSmoothFanoOver`**:
`H^q(X, Ω^{d-1}_{X/k} ⊗ ω_{X/k}^∨) = 0` for all `q ≥ 2` (in particular `q = 2`). -/
theorem subsingleton_cohomology_exterior_pred_tensor_anticanonical_of_fano
    [hF : X.IsSmoothFanoOver k] {q : ℕ} (hq : 2 ≤ q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Subsingleton (Cohomology (X.exteriorDifferentials k (d - 1) ⊗
      (anticanonicalSheaf k X).obj) q) :=
  subsingleton_cohomology_exteriorDifferentials_pred_tensor_anticanonical k X d
    hF.isAmple_anticanonicalClass hq

include d in
/-- **Structure-sheaf acyclicity for smooth projective Fano varieties** in characteristic zero. -/
theorem isCohomologicallyAcyclic_unit_of_isSmoothFanoOver [hF : X.IsSmoothFanoOver k] :
    Scheme.Modules.IsCohomologicallyAcyclic (𝟙_ X.Modules) :=
  isCohomologicallyAcyclic_unit_of_isAmple_anticanonicalClass k X d hF.isAmple_anticanonicalClass

include d in
/-- **Higher structure-sheaf vanishing (`q ≥ 1`)** for smooth projective Fano varieties. -/
theorem subsingleton_cohomology_unit_of_isSmoothFanoOver [hF : X.IsSmoothFanoOver k]
    {q : ℕ} (hq : 1 ≤ q) : Subsingleton (Cohomology (𝟙_ X.Modules) q) :=
  (isCohomologicallyAcyclic_unit_of_isSmoothFanoOver k X d).subsingleton_cohomology_of_pos
    (by omega)

/-- **Tangent-bundle unobstructedness transfer**: along any isomorphism
`𝒯_{X/k} ≅ Ω^{d-1}_{X/k} ⊗ ω_{X/k}^∨`, `H^q(X, 𝒯_{X/k}) = 0` for all `q ≥ 2`. -/
theorem subsingleton_cohomology_tangent_of_iso_exterior [hF : X.IsSmoothFanoOver k]
    (e :
      let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
      (relativeTangentSheaf k X).obj ≅
        X.exteriorDifferentials k (d - 1) ⊗ (anticanonicalSheaf k X).obj)
    {q : ℕ} (hq : 2 ≤ q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
    Subsingleton (Cohomology (relativeTangentSheaf k X).obj q) :=
  let _ := SmoothOfRelativeDimension.smooth d (X ↘ Spec (.of k))
  subsingleton_cohomology_of_iso e q
    (subsingleton_cohomology_exterior_pred_tensor_anticanonical_of_fano k X d hq)

end FanoAkizukiNakanoUnobstructed

section DimOneAndProjectiveLine
open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

/-- In relative dimension `1`, the canonical isomorphism `𝒯_{X/R} ≅ Ω^0_{X/R} ⊗ ω_{X/R}^∨`. -/
noncomputable def relativeTangentSheafIsoExteriorZeroTensorAnticanonical
    (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of R))] :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
    (relativeTangentSheaf R X).obj ≅
      X.exteriorDifferentials R 0 ⊗ (anticanonicalSheaf R X).obj :=
  let _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of R))
  relativeTangentSheafIsoAnticanonicalSheaf R X ≪≫
    (λ_ (anticanonicalSheaf R X).obj).symm ≪≫
    whiskerRightIso (Scheme.exteriorDifferentialsZeroIso R X).symm (anticanonicalSheaf R X).obj

/-- Unconditional (under standard Lean axioms) tangent unobstructedness in relative dimension `1`
  (`q
≥ 2`). -/
theorem subsingleton_cohomology_tangent_of_isSmoothFanoOver_dim_one
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [X.IsProjectiveOver k]
    [X.IsSmoothFanoOver k] {q : ℕ} (hq : 2 ≤ q) :
    let +zeta _ := SmoothOfRelativeDimension.smooth 1 (X ↘ Spec (.of k))
    Subsingleton (Cohomology (relativeTangentSheaf k X).obj q) :=
  subsingleton_cohomology_tangent_of_iso_exterior k X 1
    (relativeTangentSheafIsoExteriorZeroTensorAnticanonical k X) hq

/-- Instantiation on `ℙ¹_ℚ`: `H^q(ℙ¹_ℚ, Ω^0_{ℙ¹_ℚ/ℚ} ⊗ ω_{ℙ¹_ℚ/ℚ}^∨) = 0` for `q ≥ 2`. -/
theorem subsingleton_cohomology_exterior_zero_tensor_anticanonical_projectiveLine_rat
    {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (Cohomology ((projectiveLine ℚ).exteriorDifferentials ℚ 0 ⊗
      (anticanonicalSheaf ℚ (projectiveLine ℚ)).obj) q) :=
  subsingleton_cohomology_exterior_pred_tensor_anticanonical_of_fano ℚ (projectiveLine ℚ) 1 hq

/-- Instantiation on `ℙ¹_ℚ`: `H^q(ℙ¹_ℚ, 𝒪_{ℙ¹_ℚ}) = 0` for `q ≥ 1`. -/
theorem subsingleton_cohomology_unit_projectiveLine_rat {q : ℕ} (hq : 1 ≤ q) :
    Subsingleton (Cohomology (𝟙_ (projectiveLine ℚ).Modules) q) :=
  subsingleton_cohomology_unit_of_isSmoothFanoOver ℚ (projectiveLine ℚ) 1 hq

/-- Instantiation on `ℙ¹_ℚ`: unobstructedness `H^2(ℙ¹_ℚ, 𝒯_{ℙ¹_ℚ/ℚ}) = 0` via Akizuki–Nakano. -/
theorem subsingleton_cohomology_two_tangent_projectiveLine_rat_of_akizukiNakano :
    Subsingleton (Cohomology (relativeTangentSheaf ℚ (projectiveLine ℚ)).obj 2) :=
  subsingleton_cohomology_tangent_of_iso_exterior ℚ (projectiveLine ℚ) 1
    (relativeTangentSheafIsoExteriorZeroTensorAnticanonical ℚ (projectiveLine ℚ)) le_rfl

end DimOneAndProjectiveLine
end AlgebraicGeometry
