module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_3_3P3.ModulatedGroup

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Unitary Characters and Cyclic-Subgroup Annihilators on Modulated LCA Groups

This module develops the unitary character theory and cyclic-subgroup annihilator parametrization
on an $\mathbb{R}_{>0}$-modulated locally compact abelian group $(G, |\cdot|_G, \tau)$
(`HarmonicAnalysis.SchwartzBruhat.ModulatedGroup`):

1. **Modulus power characters and unitary character classification**:
   `ModulatedGroup.normImagChar` ($g \mapsto |g|_G^{i r}$), kernel restriction
   `ModulatedGroup.restrictKer`, canonical section lift `ModulatedGroup.liftKerChar`, and the
   product classification `ModulatedGroup.unitaryCharEquiv : PontryaginDual M.ker × ℝ ≃
   PontryaginDual G`.
2. **Canonical phase and cyclic annihilator parametrization**:
   For $\gamma \in G$ with $|\gamma|_G > 1$, the subgroup $\gamma^{\mathbb{Z}} \le G$ is closed and
   discrete, every unitary character $\chi \in \widehat{G}$ admits a unique phase
   $t(\chi) \in [0, 2\pi / \log |\gamma|_G)$ satisfying $|\gamma|_G^{i t(\chi)} = \chi(\gamma)$
   (`ModulatedGroup.gammaPhase`, `ModulatedGroup.existsUnique_gammaPhase`), the adjusted character
   $\chi' = \chi |\cdot|_G^{-i t(\chi)}$ (`ModulatedGroup.gammaAdjustedChar`) vanishes on
   $\gamma^{\mathbb{Z}}$, and any choice of lifts $\widetilde{G}_1$ of $\widehat{G}_1$ induces a
   bijection `ModulatedGroup.zpowersAnnihilatorEquiv : PontryaginDual M.ker × ℤ ≃
   zpowersAnnihilator γ`.
3. **Canonical Haar measure pushforward**:
   `ModulatedGroup.haarMeasure_map_logNorm` verifies that the canonical Haar measure
   `M.haarMeasure` pushes forward under $g \mapsto \log |g|_G$ to Lebesgue measure on $\mathbb{R}$
   (corresponding to $\mathrm{d}t / t$ on $\mathbb{R}_{>0}$).

## Main declarations

* `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.normImagChar`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.restrictKer`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.liftKerChar`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.unitaryCharEquiv`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.existsUnique_normImagChar_of_restrictKer_eq`.
* `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.gammaPhase`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.gammaPhase_mem_Ico`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.exp_gammaPhase_eq`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.existsUnique_gammaPhase`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.gammaAdjustedChar`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.gammaAdjustedChar_apply_gamma`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.zpowersAnnihilator`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.zpowersAnnihilatorParam`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.zpowersAnnihilatorEquiv`.
* `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.isClosed_zpowers_of_one_lt_realNorm`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.discreteTopology_zpowers_of_one_lt_realNorm`,
  `HarmonicAnalysis.SchwartzBruhat.ModulatedGroup.haarMeasure_map_logNorm`.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped NNReal Real

namespace HarmonicAnalysis.SchwartzBruhat

namespace ModulatedGroup

section UnitaryChars

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- The unitary modulus-power character $g \mapsto |g|_G^{i r} = \exp(i r \log |g|_G)$ on a
modulated group `G`. -/
def normImagChar (r : ℝ) : PontryaginDual G where
  toFun g := Circle.exp (r * Real.log (M.realNorm g))
  map_one' := by simp
  map_mul' g h := by
    rw [M.realNorm_mul, Real.log_mul (M.realNorm_ne_zero g) (M.realNorm_ne_zero h), mul_add,
      Circle.exp_add]
  continuous_toFun :=
    Circle.exp.continuous.comp
      (continuous_const.mul (M.continuous_realNorm.log M.realNorm_ne_zero))

/-- Definitional unfolding of `ModulatedGroup.normImagChar`. -/
theorem normImagChar_def (r : ℝ) (g : G) :
    M.normImagChar r g = Circle.exp (r * Real.log (M.realNorm g)) := by
  rfl

/-- Pointwise evaluation of `ModulatedGroup.normImagChar`. -/
@[simp, grind =]
theorem normImagChar_apply (r : ℝ) (g : G) :
    M.normImagChar r g = Circle.exp (r * Real.log (M.realNorm g)) := by
  rfl

/-- Complex coercion of `ModulatedGroup.normImagChar` as `Complex.exp`. -/
theorem coe_normImagChar_apply (r : ℝ) (g : G) :
    (M.normImagChar r g : ℂ) =
      Complex.exp (Complex.I * (r : ℂ) * (Real.log (M.realNorm g) : ℂ)) := by
  rw [normImagChar_apply, Circle.coe_exp]
  congr 1
  push_cast
  ring

/-- Complex coercion of `ModulatedGroup.normImagChar` as the complex power
`(M.realNorm g : ℂ) ^ (Complex.I * r)`. -/
theorem coe_normImagChar_eq_cpow (r : ℝ) (g : G) :
    (M.normImagChar r g : ℂ) = (M.realNorm g : ℂ) ^ (Complex.I * (r : ℂ)) := by
  rw [M.coe_normImagChar_apply,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (M.realNorm_ne_zero g)),
    ← Complex.ofReal_log (M.realNorm_pos g).le]
  congr 1
  ring

@[simp]
theorem normImagChar_zero : M.normImagChar 0 = 1 :=
  PontryaginDual.ext fun g ↦ by simp

@[simp]
theorem normImagChar_add (r₁ r₂ : ℝ) :
    M.normImagChar (r₁ + r₂) = M.normImagChar r₁ * M.normImagChar r₂ :=
  PontryaginDual.ext fun g ↦ by
    change M.normImagChar (r₁ + r₂) g = M.normImagChar r₁ g * M.normImagChar r₂ g
    rw [normImagChar_apply, normImagChar_apply, normImagChar_apply, add_mul, Circle.exp_add]

@[simp]
theorem normImagChar_neg (r : ℝ) : M.normImagChar (-r) = (M.normImagChar r)⁻¹ :=
  PontryaginDual.ext fun g ↦ by
    change M.normImagChar (-r) g = (M.normImagChar r g)⁻¹
    rw [normImagChar_apply, normImagChar_apply, neg_mul, Circle.exp_neg]

theorem normImagChar_apply_ker (r : ℝ) (k : M.ker) : M.normImagChar r (k : G) = 1 := by
  rw [normImagChar_apply, (M.realNorm_eq_one_iff_mem_ker k.1).mpr k.2, Real.log_one, mul_zero,
    Circle.exp_zero]

theorem normImagChar_apply_sectionHom (r : ℝ) (t : ℝ≥0ˣ) :
    M.normImagChar r (M.sectionHom t) = Circle.exp (r * Real.log ((t : ℝ≥0) : ℝ)) := by
  rw [normImagChar_apply, M.realNorm_sectionHom]

theorem normImagChar_apply_sectionHom_expPosReal (r u : ℝ) :
    M.normImagChar r (M.sectionHom (expPosReal u)) = Circle.exp (r * u) := by
  rw [normImagChar_apply_sectionHom, expPosReal_coe, Real.log_exp]

/-- Restriction of a continuous unitary character `χ : PontryaginDual G` to the compact
norm-one kernel `M.ker`. -/
def restrictKer (χ : PontryaginDual G) : PontryaginDual M.ker :=
  χ.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype M.ker)

/-- Definitional unfolding of `ModulatedGroup.restrictKer`. -/
theorem restrictKer_def (χ : PontryaginDual G) :
    M.restrictKer χ = χ.comp (TauCeti.ContinuousMonoidHom.subgroupSubtype M.ker) := by
  rfl

/-- Pointwise evaluation of `ModulatedGroup.restrictKer`. -/
@[simp, grind =]
theorem restrictKer_apply (χ : PontryaginDual G) (k : M.ker) :
    M.restrictKer χ k = χ (k : G) := by
  rfl

@[simp]
theorem restrictKer_one : M.restrictKer 1 = 1 :=
  PontryaginDual.ext fun _ ↦ rfl

@[simp]
theorem restrictKer_mul (χ₁ χ₂ : PontryaginDual G) :
    M.restrictKer (χ₁ * χ₂) = M.restrictKer χ₁ * M.restrictKer χ₂ :=
  PontryaginDual.ext fun _ ↦ rfl

@[simp]
theorem restrictKer_inv (χ : PontryaginDual G) :
    M.restrictKer χ⁻¹ = (M.restrictKer χ)⁻¹ :=
  PontryaginDual.ext fun _ ↦ rfl

@[simp]
theorem restrictKer_normImagChar (r : ℝ) : M.restrictKer (M.normImagChar r) = 1 :=
  PontryaginDual.ext fun k ↦ M.normImagChar_apply_ker r k

/-- Canonical section-induced lift of a character `ω : PontryaginDual M.ker` to
`PontryaginDual G`, trivial on `M.sectionHom '' univ`. -/
def liftKerChar (ω : PontryaginDual M.ker) : PontryaginDual G where
  toFun g := ω (M.splitEquiv g).1
  map_one' := by simp
  map_mul' g h := by simp [map_mul]
  continuous_toFun := ω.continuous.comp (continuous_fst.comp M.splitEquiv.continuous)

/-- Definitional unfolding of `ModulatedGroup.liftKerChar`. -/
theorem liftKerChar_def (ω : PontryaginDual M.ker) (g : G) :
    M.liftKerChar ω g = ω (M.splitEquiv g).1 := by
  rfl

/-- Pointwise evaluation of `ModulatedGroup.liftKerChar`. -/
@[simp, grind =]
theorem liftKerChar_apply (ω : PontryaginDual M.ker) (g : G) :
    M.liftKerChar ω g = ω (M.splitEquiv g).1 := by
  rfl

private lemma splitEquiv_fst_ker (k : M.ker) : (M.splitEquiv (k : G)).1 = k :=
  Subtype.ext <| by
    rw [M.coe_splitEquiv_fst, M.mem_ker_iff.mp k.2, map_one, inv_one, mul_one]

private lemma splitEquiv_fst_sectionHom (t : ℝ≥0ˣ) : (M.splitEquiv (M.sectionHom t)).1 = 1 :=
  Subtype.ext <| by
    rw [M.coe_splitEquiv_fst, M.norm_sectionHom t, mul_inv_cancel]
    rfl

@[simp]
theorem restrictKer_liftKerChar (ω : PontryaginDual M.ker) :
    M.restrictKer (M.liftKerChar ω) = ω :=
  PontryaginDual.ext fun k ↦ by
    rw [restrictKer_apply, liftKerChar_apply, M.splitEquiv_fst_ker]

theorem liftKerChar_sectionHom (ω : PontryaginDual M.ker) (t : ℝ≥0ˣ) :
    M.liftKerChar ω (M.sectionHom t) = 1 := by
  rw [liftKerChar_apply, M.splitEquiv_fst_sectionHom, map_one]

omit [IsTopologicalGroup G] in
/-- Embed a unitary character `χ : PontryaginDual G` into the quasi-character group `G →ₜ* ℂˣ`. -/
private def unitaryToQuasiChar (χ : PontryaginDual G) : G →ₜ* ℂˣ where
  toFun g := Units.mk0 (χ g : ℂ) (Circle.coe_ne_zero _)
  map_one' := Units.ext (by simp)
  map_mul' g h := Units.ext (by simp)
  continuous_toFun :=
    Units.isEmbedding_val₀.continuous_iff.mpr (continuous_subtype_val.comp χ.continuous)

omit [IsTopologicalGroup G] in
private lemma coe_unitaryToQuasiChar_apply (χ : PontryaginDual G) (g : G) :
    (unitaryToQuasiChar χ g : ℂ) = (χ g : ℂ) := by
  rfl

private lemma quasiCharRe_unitaryToQuasiChar (χ : PontryaginDual G) :
    M.quasiCharRe (unitaryToQuasiChar χ) = 0 := by
  refine M.quasiCharRe_eq_of_norm_eq_rpow fun g ↦ ?_
  rw [coe_unitaryToQuasiChar_apply, Circle.norm_coe, Real.rpow_zero]

/-- Classification of continuous unitary characters on a modulated group:
`PontryaginDual M.ker × ℝ ≃ PontryaginDual G`, sending `(ω, r)` to
`M.liftKerChar ω * M.normImagChar r`. -/
def unitaryCharEquiv : PontryaginDual M.ker × ℝ ≃ PontryaginDual G where
  toFun p := M.liftKerChar p.1 * M.normImagChar p.2
  invFun χ := (M.restrictKer χ, (M.quasiCharEquiv.symm (unitaryToQuasiChar χ)).2.im)
  left_inv p := by
    rcases p with ⟨ω, r⟩
    apply Prod.ext
    · simp
    · set c : G →ₜ* ℂˣ := unitaryToQuasiChar (M.liftKerChar ω * M.normImagChar r)
      have hc : c = M.quasiChar ω ((r : ℂ) * Complex.I) := by
        ext g
        change (unitaryToQuasiChar (M.liftKerChar ω * M.normImagChar r) g : ℂ) =
          (M.quasiChar ω ((r : ℂ) * Complex.I) g : ℂ)
        rw [coe_unitaryToQuasiChar_apply, M.quasiChar_apply_coe]
        change (M.liftKerChar ω g : ℂ) * (M.normImagChar r g : ℂ) = _
        rw [M.liftKerChar_apply, M.coe_normImagChar_apply]
        congr 2
        ring
      change (M.quasiCharEquiv.symm c).2.im = r
      have hsymm : M.quasiCharEquiv.symm c = (ω, (r : ℂ) * Complex.I) := by
        rw [hc]
        exact M.quasiCharEquiv.symm_apply_apply (ω, (r : ℂ) * Complex.I)
      rw [hsymm]
      simp
  right_inv χ := by
    set p := M.quasiCharEquiv.symm (unitaryToQuasiChar χ)
    have hre : p.2.re = 0 := by
      rw [M.quasiCharEquiv_symm_apply_snd_re, M.quasiCharRe_unitaryToQuasiChar]
    have hp2 : p.2 = (p.2.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hre]
    have hq : M.quasiChar p.1 p.2 = unitaryToQuasiChar χ :=
      M.quasiCharEquiv.apply_symm_apply (unitaryToQuasiChar χ)
    have hp1 : p.1 = M.restrictKer χ := by
      refine PontryaginDual.ext fun k ↦ Subtype.ext ?_
      have hval := congrArg (fun f : G →ₜ* ℂˣ ↦ (f (k : G) : ℂ)) hq
      rw [M.quasiChar_apply_coe, M.splitEquiv_fst_ker,
        (M.realNorm_eq_one_iff_mem_ker k.1).mpr k.2, Real.log_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, coe_unitaryToQuasiChar_apply] at hval
      exact hval
    refine PontryaginDual.ext fun g ↦ Subtype.ext ?_
    have hval := congrArg (fun f : G →ₜ* ℂˣ ↦ (f g : ℂ)) hq
    rw [M.quasiChar_apply_coe, hp1, hp2, coe_unitaryToQuasiChar_apply] at hval
    change (M.liftKerChar (M.restrictKer χ) g : ℂ) * (M.normImagChar p.2.im g : ℂ) = (χ g : ℂ)
    rw [M.liftKerChar_apply, M.coe_normImagChar_apply, ← hval]
    congr 2
    ring

/-- Evaluation of `ModulatedGroup.unitaryCharEquiv`. -/
@[simp, grind =]
theorem unitaryCharEquiv_apply (p : PontryaginDual M.ker × ℝ) :
    M.unitaryCharEquiv p = M.liftKerChar p.1 * M.normImagChar p.2 := by
  rfl

/-- Any two unitary characters of `G` with the same restriction to `M.ker` differ by a unique
modulus-power character `M.normImagChar r`. -/
theorem existsUnique_normImagChar_of_restrictKer_eq {χ₀ χ : PontryaginDual G}
    (h : M.restrictKer χ = M.restrictKer χ₀) :
    ∃! r : ℝ, χ = χ₀ * M.normImagChar r := by
  let p₀ := M.unitaryCharEquiv.symm χ₀
  let p := M.unitaryCharEquiv.symm χ
  have hp₀ : M.liftKerChar p₀.1 * M.normImagChar p₀.2 = χ₀ :=
    M.unitaryCharEquiv.apply_symm_apply χ₀
  have hp : M.liftKerChar p.1 * M.normImagChar p.2 = χ :=
    M.unitaryCharEquiv.apply_symm_apply χ
  have hfst : p.1 = p₀.1 := by
    have h1 : M.restrictKer (M.liftKerChar p.1 * M.normImagChar p.2) = p.1 := by simp
    have h0 : M.restrictKer (M.liftKerChar p₀.1 * M.normImagChar p₀.2) = p₀.1 := by simp
    rw [← h1, hp, h, ← hp₀, h0]
  refine ⟨p.2 - p₀.2, ?_, fun r hr ↦ ?_⟩
  · dsimp only
    rw [← hp, ← hp₀, hfst, mul_assoc, ← M.normImagChar_add, add_sub_cancel]
  · dsimp only at hr
    have heq : M.unitaryCharEquiv (p₀.1, p₀.2 + r) = M.unitaryCharEquiv (p₀.1, p.2) := by
      rw [M.unitaryCharEquiv_apply, M.unitaryCharEquiv_apply, M.normImagChar_add, ← mul_assoc,
        hp₀, ← hr, ← hfst, hp]
    have hpair := M.unitaryCharEquiv.injective heq
    have hsnd : p₀.2 + r = p.2 := congrArg Prod.snd hpair
    linarith

end UnitaryChars

/-! ### Canonical phase and parametrization of the annihilator of `γ^ℤ` -/

section Annihilator

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (M : ModulatedGroup G)

/-- Canonical angle in `[0, 2π)` satisfying `Circle.exp (argIco z) = z`. -/
private def argIco (z : Circle) : ℝ :=
  if 0 ≤ Complex.arg (z : ℂ) then Complex.arg (z : ℂ) else Complex.arg (z : ℂ) + 2 * Real.pi

private lemma argIco_mem_Ico (z : Circle) : argIco z ∈ Set.Ico 0 (2 * Real.pi) := by
  unfold argIco
  have hlo : -Real.pi < Complex.arg (z : ℂ) := Complex.neg_pi_lt_arg z
  have hhi : Complex.arg (z : ℂ) ≤ Real.pi := Complex.arg_le_pi z
  split_ifs with h
  · exact ⟨h, by linarith [Real.pi_pos]⟩
  · push Not at h
    exact ⟨by linarith, by linarith⟩

private lemma exp_argIco (z : Circle) : Circle.exp (argIco z) = z := by
  unfold argIco
  split_ifs with h
  · exact Circle.exp_arg z
  · rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]

/-- For `γ : G` with `1 < M.realNorm γ` and `χ : PontryaginDual G`, the unique phase
`t(χ) ∈ [0, 2π / log |γ|_G)` satisfying `exp (i t(χ) log |γ|_G) = χ γ`. -/
def gammaPhase (γ : G) (_hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) : ℝ :=
  argIco (χ γ) / Real.log (M.realNorm γ)

/-- Definitional unfolding of `ModulatedGroup.gammaPhase`. -/
theorem gammaPhase_def (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) :
    M.gammaPhase γ hγ χ =
      (if 0 ≤ Complex.arg (χ γ : ℂ) then Complex.arg (χ γ : ℂ)
        else Complex.arg (χ γ : ℂ) + 2 * Real.pi) / Real.log (M.realNorm γ) := by
  rfl

/-- `M.gammaPhase γ hγ χ` lies in `[0, 2π / log |γ|_G)`. -/
theorem gammaPhase_mem_Ico (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) :
    M.gammaPhase γ hγ χ ∈ Set.Ico 0 (2 * Real.pi / Real.log (M.realNorm γ)) := by
  have hlog : 0 < Real.log (M.realNorm γ) := Real.log_pos hγ
  have harg := argIco_mem_Ico (χ γ)
  exact ⟨div_nonneg harg.1 hlog.le, div_lt_div_of_pos_right harg.2 hlog⟩

/-- Fundamental equation `Circle.exp (t(χ) * log |γ|_G) = χ γ`. -/
@[simp]
theorem exp_gammaPhase_eq (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) :
    Circle.exp (M.gammaPhase γ hγ χ * Real.log (M.realNorm γ)) = χ γ := by
  have hlog : Real.log (M.realNorm γ) ≠ 0 := (Real.log_pos hγ).ne'
  rw [gammaPhase, div_mul_cancel₀ _ hlog, exp_argIco]

/-- Complex-power form of the phase relation: `|γ|_G^{i t(χ)} = χ γ`. -/
theorem normReal_cpow_gammaPhase_eq (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) :
    (M.realNorm γ : ℂ) ^ (Complex.I * (M.gammaPhase γ hγ χ : ℂ)) = (χ γ : ℂ) := by
  rw [← M.coe_normImagChar_eq_cpow, M.normImagChar_apply, M.exp_gammaPhase_eq]

/-- Unique existence of the phase `t(χ) ∈ [0, 2π / log |γ|_G)` satisfying
`Circle.exp (t * log |γ|_G) = χ γ`. -/
theorem existsUnique_gammaPhase (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) :
    ∃! t : ℝ, t ∈ Set.Ico 0 (2 * Real.pi / Real.log (M.realNorm γ)) ∧
      Circle.exp (t * Real.log (M.realNorm γ)) = χ γ := by
  have hlog : 0 < Real.log (M.realNorm γ) := Real.log_pos hγ
  refine ⟨M.gammaPhase γ hγ χ, ⟨M.gammaPhase_mem_Ico γ hγ χ, M.exp_gammaPhase_eq γ hγ χ⟩,
    fun t ⟨ht, hexp⟩ ↦ ?_⟩
  have ht_mul : t * Real.log (M.realNorm γ) ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg ht.1 hlog.le, (lt_div_iff₀ hlog).mp ht.2⟩
  have h0_mul : M.gammaPhase γ hγ χ * Real.log (M.realNorm γ) ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨mul_nonneg (M.gammaPhase_mem_Ico γ hγ χ).1 hlog.le,
      (lt_div_iff₀ hlog).mp (M.gammaPhase_mem_Ico γ hγ χ).2⟩
  have heq : t * Real.log (M.realNorm γ) = M.gammaPhase γ hγ χ * Real.log (M.realNorm γ) :=
    Circle.exp_injOn_Ico (by linarith [Real.pi_pos]) ht_mul h0_mul
      (hexp.trans (M.exp_gammaPhase_eq γ hγ χ).symm)
  exact mul_right_cancel₀ hlog.ne' heq

/-- If `χ γ = 1`, then `M.gammaPhase γ hγ χ = 0`. -/
theorem gammaPhase_eq_zero_of_apply_eq_one {γ : G} (hγ : 1 < M.realNorm γ) {χ : PontryaginDual G}
    (h1 : χ γ = 1) : M.gammaPhase γ hγ χ = 0 := by
  have hlog : 0 < Real.log (M.realNorm γ) := Real.log_pos hγ
  exact ((M.existsUnique_gammaPhase γ hγ χ).unique
    ⟨M.gammaPhase_mem_Ico γ hγ χ, M.exp_gammaPhase_eq γ hγ χ⟩
    ⟨⟨le_rfl, div_pos Real.two_pi_pos hlog⟩, by simp [h1]⟩)

/-- The $\gamma$-adjusted unitary character $\chi' := \chi |\cdot|_G^{-i t(\chi)}$, which has
the same restriction to `M.ker` as `χ` and satisfies `χ' γ = 1`. -/
def gammaAdjustedChar (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) :
    PontryaginDual G :=
  χ * M.normImagChar (-M.gammaPhase γ hγ χ)

/-- Definitional unfolding of `ModulatedGroup.gammaAdjustedChar`. -/
theorem gammaAdjustedChar_def (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) :
    M.gammaAdjustedChar γ hγ χ = χ * M.normImagChar (-M.gammaPhase γ hγ χ) := by
  rfl

/-- `M.gammaAdjustedChar γ hγ χ` evaluates to `1` at `γ`. -/
@[simp]
theorem gammaAdjustedChar_apply_gamma (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) :
    M.gammaAdjustedChar γ hγ χ γ = 1 := by
  change χ γ * M.normImagChar (-M.gammaPhase γ hγ χ) γ = 1
  rw [M.normImagChar_apply, neg_mul, Circle.exp_neg, M.exp_gammaPhase_eq, mul_inv_cancel]

/-- `M.gammaAdjustedChar γ hγ χ` is trivial on the cyclic subgroup `Subgroup.zpowers γ`. -/
theorem gammaAdjustedChar_apply_zpow (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G)
    (n : ℤ) : M.gammaAdjustedChar γ hγ χ (γ ^ n) = 1 := by
  rw [map_zpow, M.gammaAdjustedChar_apply_gamma, one_zpow]

/-- `M.gammaAdjustedChar γ hγ χ` has the same restriction to `M.ker` as `χ`. -/
@[simp]
theorem restrictKer_gammaAdjustedChar (γ : G) (hγ : 1 < M.realNorm γ) (χ : PontryaginDual G) :
    M.restrictKer (M.gammaAdjustedChar γ hγ χ) = M.restrictKer χ := by
  rw [gammaAdjustedChar_def, M.restrictKer_mul, M.restrictKer_normImagChar, mul_one]

omit [IsTopologicalGroup G] in
/-- The annihilator of the cyclic subgroup `γ^ℤ` in `PontryaginDual G`. -/
def zpowersAnnihilator (γ : G) : Set (PontryaginDual G) :=
  {η : PontryaginDual G | ∀ g ∈ Subgroup.zpowers γ, η g = 1}

omit [IsTopologicalGroup G] in
/-- Definitional unfolding of `ModulatedGroup.zpowersAnnihilator`. -/
theorem zpowersAnnihilator_def (γ : G) :
    zpowersAnnihilator γ = {η : PontryaginDual G | ∀ g ∈ Subgroup.zpowers γ, η g = 1} := by
  rfl

omit [IsTopologicalGroup G] in
/-- A continuous character vanishes on `γ^ℤ` if and only if it evaluates to `1` at `γ`. -/
@[simp]
theorem mem_zpowersAnnihilator_iff {γ : G} {η : PontryaginDual G} :
    η ∈ zpowersAnnihilator γ ↔ η γ = 1 := by
  rw [zpowersAnnihilator_def]
  constructor
  · intro h
    exact h γ (Subgroup.mem_zpowers γ)
  · intro h g hg
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    rw [map_zpow, h, one_zpow]

/-- The cyclic subgroup `γ^ℤ` is discrete whenever `1 < M.realNorm γ`. -/
theorem discreteTopology_zpowers_of_one_lt_realNorm {γ : G} (hγ : 1 < M.realNorm γ) :
    DiscreteTopology (Subgroup.zpowers γ) := by
  have hlog : 0 < Real.log (M.realNorm γ) := Real.log_pos hγ
  refine discreteTopology_of_isOpen_singleton_one ?_
  let U : Set G := (fun g : G ↦ Real.log (M.realNorm g)) ⁻¹'
    Set.Ioo (-Real.log (M.realNorm γ)) (Real.log (M.realNorm γ))
  have hU_open : IsOpen U := isOpen_Ioo.preimage (M.continuous_realNorm.log M.realNorm_ne_zero)
  have hpre : ((↑) : Subgroup.zpowers γ → G) ⁻¹' U = {1} := by
    ext ⟨g, hg⟩
    simp only [Set.mem_preimage, U, Set.mem_Ioo, Set.mem_singleton_iff, Subtype.ext_iff,
      OneMemClass.coe_one]
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    have hnorm : M.realNorm (γ ^ n) = M.realNorm γ ^ n := by
      simp [ModulatedGroup.realNorm_def]
    rw [hnorm, Real.log_zpow]
    constructor
    · rintro ⟨h1, h2⟩
      have hn1 : (-1 : ℝ) < (n : ℝ) := by nlinarith
      have hn2 : (n : ℝ) < 1 := by nlinarith
      have hn1' : (-1 : ℤ) < n := by exact_mod_cast hn1
      have hn2' : n < (1 : ℤ) := by exact_mod_cast hn2
      have hn0 : n = 0 := by omega
      simp [hn0]
    · intro h
      have h0 : (n : ℝ) * Real.log (M.realNorm γ) = 0 := by
        have h' := congrArg (fun x : G ↦ Real.log (M.realNorm x)) h
        rw [hnorm, Real.log_zpow, M.realNorm_one, Real.log_one] at h'
        exact h'
      rw [h0]
      exact ⟨neg_lt_zero.mpr hlog, hlog⟩
  rw [← hpre]
  exact hU_open.preimage continuous_subtype_val

/-- The cyclic subgroup `γ^ℤ` is closed in `G` whenever `1 < M.realNorm γ`. -/
theorem isClosed_zpowers_of_one_lt_realNorm [T2Space G] {γ : G} (hγ : 1 < M.realNorm γ) :
    IsClosed (Subgroup.zpowers γ : Set G) := by
  have hlog : 0 < Real.log (M.realNorm γ) := Real.log_pos hγ
  rw [← closure_eq_iff_isClosed]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) subset_closure
  let r : ℝ := Real.log (M.realNorm x)
  let U : Set G := (fun g : G ↦ Real.log (M.realNorm g)) ⁻¹' Set.Ioo (r - 1) (r + 1)
  have hU_open : IsOpen U := isOpen_Ioo.preimage (M.continuous_realNorm.log M.realNorm_ne_zero)
  have hxU : x ∈ U := ⟨by linarith, by linarith⟩
  let a : ℤ := ⌊(r - 1) / Real.log (M.realNorm γ)⌋
  let b : ℤ := ⌈(r + 1) / Real.log (M.realNorm γ)⌉
  have hfin : (U ∩ (Subgroup.zpowers γ : Set G)).Finite := by
    refine ((Set.finite_Icc a b).image (fun n : ℤ ↦ γ ^ n)).subset ?_
    rintro g ⟨hgU, hgZ⟩
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hgZ
    have hnorm : Real.log (M.realNorm (γ ^ n)) = (n : ℝ) * Real.log (M.realNorm γ) := by
      simp [ModulatedGroup.realNorm_def, Real.log_zpow]
    rw [Set.mem_preimage, hnorm, Set.mem_Ioo] at hgU
    refine ⟨n, ⟨?_, ?_⟩, rfl⟩
    · exact Int.cast_le (R := ℝ).mp ((Int.floor_le _).trans ((div_lt_iff₀ hlog).mpr hgU.1).le)
    · exact Int.cast_le (R := ℝ).mp (((lt_div_iff₀ hlog).mpr hgU.2).le.trans (Int.le_ceil _))
  have hcl : x ∈ closure (U ∩ (Subgroup.zpowers γ : Set G)) := by
    rw [mem_closure_iff] at hx ⊢
    intro V hV hxV
    obtain ⟨y, hyVU, hyZ⟩ := hx (V ∩ U) (hV.inter hU_open) ⟨hxV, hxU⟩
    exact ⟨y, hyVU.1, hyVU.2, hyZ⟩
  rw [hfin.isClosed.closure_eq] at hcl
  exact hcl.2

/-- Parametrization map of the annihilator `(γ^ℤ)^⊥` determined by a choice of lifts
`lift : PontryaginDual M.ker → PontryaginDual G` of characters of `M.ker`:
`(ω, m) ↦ lift ω * |·|_G^{i (2π m / log |γ|_G - t(lift ω))}`. -/
def zpowersAnnihilatorParam (γ : G) (hγ : 1 < M.realNorm γ)
    (lift : PontryaginDual M.ker → PontryaginDual G) (ω : PontryaginDual M.ker) (m : ℤ) :
    PontryaginDual G :=
  lift ω *
    M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - M.gammaPhase γ hγ (lift ω))

/-- Definitional unfolding of `ModulatedGroup.zpowersAnnihilatorParam`. -/
theorem zpowersAnnihilatorParam_def (γ : G) (hγ : 1 < M.realNorm γ)
    (lift : PontryaginDual M.ker → PontryaginDual G) (ω : PontryaginDual M.ker) (m : ℤ) :
    M.zpowersAnnihilatorParam γ hγ lift ω m =
      lift ω * M.normImagChar
        (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - M.gammaPhase γ hγ (lift ω)) := by
  rfl

/-- Every character produced by `M.zpowersAnnihilatorParam` lies in `zpowersAnnihilator γ`. -/
theorem zpowersAnnihilatorParam_mem (γ : G) (hγ : 1 < M.realNorm γ)
    (lift : PontryaginDual M.ker → PontryaginDual G) (ω : PontryaginDual M.ker) (m : ℤ) :
    M.zpowersAnnihilatorParam γ hγ lift ω m ∈ zpowersAnnihilator γ := by
  rw [mem_zpowersAnnihilator_iff, zpowersAnnihilatorParam_def]
  have hlog : Real.log (M.realNorm γ) ≠ 0 := (Real.log_pos hγ).ne'
  change lift ω γ *
    M.normImagChar (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - M.gammaPhase γ hγ (lift ω))
      γ = 1
  rw [M.normImagChar_apply]
  have hmul :
      (2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) - M.gammaPhase γ hγ (lift ω)) *
        Real.log (M.realNorm γ) =
      (m : ℝ) * (2 * Real.pi) - M.gammaPhase γ hγ (lift ω) * Real.log (M.realNorm γ) := by
    rw [sub_mul, div_mul_cancel₀ _ hlog]
    ring
  rw [hmul, Circle.exp_sub, Circle.exp_int_mul_two_pi, one_div, M.exp_gammaPhase_eq,
    mul_inv_cancel]

/-- **Bijective parametrization of the cyclic annihilator `(γ^ℤ)^⊥`:** for any choice of lifts
`lift : PontryaginDual M.ker → PontryaginDual G` satisfying `M.restrictKer (lift ω) = ω`, the
characters trivial on `γ^ℤ` are parametrized bijectively by `PontryaginDual M.ker × ℤ` via
`(ω, m) ↦ lift ω * |·|_G^{i (2π m / log |γ|_G - t(lift ω))}`. -/
def zpowersAnnihilatorEquiv (γ : G) (hγ : 1 < M.realNorm γ)
    (lift : PontryaginDual M.ker → PontryaginDual G)
    (hlift : ∀ ω : PontryaginDual M.ker, M.restrictKer (lift ω) = ω) :
    PontryaginDual M.ker × ℤ ≃ zpowersAnnihilator γ :=
  Equiv.ofBijective
    (fun p ↦ ⟨M.zpowersAnnihilatorParam γ hγ lift p.1 p.2,
      M.zpowersAnnihilatorParam_mem γ hγ lift p.1 p.2⟩)
    ⟨by
      rintro ⟨ω₁, m₁⟩ ⟨ω₂, m₂⟩ h
      have heq : M.zpowersAnnihilatorParam γ hγ lift ω₁ m₁ =
          M.zpowersAnnihilatorParam γ hγ lift ω₂ m₂ :=
        congrArg Subtype.val h
      have hω : ω₁ = ω₂ := by
        have hres := congrArg M.restrictKer heq
        simpa only [zpowersAnnihilatorParam_def, M.restrictKer_mul, M.restrictKer_normImagChar,
          mul_one, hlift] using hres
      subst hω
      have huniq := M.existsUnique_normImagChar_of_restrictKer_eq
        (χ₀ := lift ω₁) (χ := M.zpowersAnnihilatorParam γ hγ lift ω₁ m₁)
        (by simp [zpowersAnnihilatorParam_def])
      have hr : 2 * Real.pi * (m₁ : ℝ) / Real.log (M.realNorm γ) - M.gammaPhase γ hγ (lift ω₁) =
          2 * Real.pi * (m₂ : ℝ) / Real.log (M.realNorm γ) - M.gammaPhase γ hγ (lift ω₁) :=
        huniq.unique rfl heq
      have hlog : Real.log (M.realNorm γ) ≠ 0 := (Real.log_pos hγ).ne'
      have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
      have hmR : (m₁ : ℝ) = (m₂ : ℝ) := by
        have h1 : 2 * Real.pi * (m₁ : ℝ) / Real.log (M.realNorm γ) =
            2 * Real.pi * (m₂ : ℝ) / Real.log (M.realNorm γ) := by linarith
        have h2 : 2 * Real.pi * (m₁ : ℝ) = 2 * Real.pi * (m₂ : ℝ) :=
          (div_left_inj₀ hlog).mp h1
        exact mul_left_cancel₀ hpi h2
      exact Prod.ext rfl (Int.cast_injective hmR),
    by
      rintro ⟨η, hη⟩
      set ω : PontryaginDual M.ker := M.restrictKer η
      have hres : M.restrictKer η = M.restrictKer (lift ω) := by simp [ω, hlift]
      obtain ⟨r, hr, _⟩ := M.existsUnique_normImagChar_of_restrictKer_eq hres
      have hηγ : η γ = 1 := mem_zpowersAnnihilator_iff.mp hη
      have hγ_eq : Circle.exp ((r + M.gammaPhase γ hγ (lift ω)) * Real.log (M.realNorm γ)) = 1 := by
        rw [add_mul, Circle.exp_add, M.exp_gammaPhase_eq]
        have hval := congrArg (fun f : PontryaginDual G ↦ f γ) hr
        change η γ = lift ω γ * M.normImagChar r γ at hval
        rw [hηγ, M.normImagChar_apply] at hval
        rw [mul_comm, ← hval]
      rw [← Circle.exp_zero, Circle.exp_eq_exp] at hγ_eq
      obtain ⟨m, hm⟩ := hγ_eq
      have hlog : Real.log (M.realNorm γ) ≠ 0 := (Real.log_pos hγ).ne'
      have hr_eq : r = 2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) -
          M.gammaPhase γ hγ (lift ω) := by
        have h1 : (r + M.gammaPhase γ hγ (lift ω)) * Real.log (M.realNorm γ) =
            2 * Real.pi * (m : ℝ) := by linarith
        have h2 : r + M.gammaPhase γ hγ (lift ω) =
            2 * Real.pi * (m : ℝ) / Real.log (M.realNorm γ) :=
          (eq_div_iff hlog).mpr h1
        linarith
      refine ⟨(ω, m), Subtype.ext ?_⟩
      change M.zpowersAnnihilatorParam γ hγ lift ω m = η
      rw [zpowersAnnihilatorParam_def, ← hr_eq, ← hr]⟩

/-- Evaluation of `ModulatedGroup.zpowersAnnihilatorEquiv`. -/
@[simp, grind =]
theorem coe_zpowersAnnihilatorEquiv_apply (γ : G) (hγ : 1 < M.realNorm γ)
    (lift : PontryaginDual M.ker → PontryaginDual G)
    (hlift : ∀ ω : PontryaginDual M.ker, M.restrictKer (lift ω) = ω)
    (p : PontryaginDual M.ker × ℤ) :
    (M.zpowersAnnihilatorEquiv γ hγ lift hlift p : PontryaginDual G) =
      M.zpowersAnnihilatorParam γ hγ lift p.1 p.2 := by
  rfl

end Annihilator

/-! ### Canonical Haar measure pushforward to logarithmic Lebesgue measure -/

section CanonicalHaar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G]
variable (M : ModulatedGroup G)

/-- The canonical Haar measure `M.haarMeasure` pushes forward under `g ↦ Real.log (M.realNorm g)`
to Lebesgue measure on `ℝ` (corresponding to `dt / t` on `ℝ_{>0}`). -/
theorem haarMeasure_map_logNorm :
    Measure.map (fun g : G ↦ Real.log (M.realNorm g)) M.haarMeasure = (volume : Measure ℝ) := by
  have hmeas_log : Measurable (fun g : G ↦ Real.log (M.realNorm g)) :=
    (M.continuous_realNorm.log M.realNorm_ne_zero).measurable
  have hmeas_symm : Measurable M.logSplitHomeomorph.symm :=
    M.logSplitHomeomorph.symm.continuous.measurable
  have hcomp : (fun g : G ↦ Real.log (M.realNorm g)) ∘ M.logSplitHomeomorph.symm = Prod.snd := by
    funext p
    change Real.log (M.realNorm (M.logSplitHomeomorph.symm p)) = p.2
    rw [← M.logSplitHomeomorph_apply_snd (M.logSplitHomeomorph.symm p),
      M.logSplitHomeomorph.apply_symm_apply]
  rw [M.haarMeasure_def, Measure.map_map hmeas_log hmeas_symm, hcomp, Measure.map_snd_prod,
    measure_univ, one_smul]

end CanonicalHaar

end ModulatedGroup

end HarmonicAnalysis.SchwartzBruhat
