module

public import PaperLib.AlgebraicGeometry.QuantumFlag.LaurentBundle
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
# Upper-Triangular Laurent Extensions and Nodal Tree Gluing

Building on the two-chart Laurent bundle framework in
`PaperLib.AlgebraicGeometry.QuantumFlag.LaurentBundle`, we formalize:
* **Upper-triangular block-extension vanishing, $H^0$ kernel splitting, and sharpness**:
  For $\Psi(u_1, u_2) = (A(z) u_1 + B(z) u_2,\; u_2)$ (`upperTriangularTransition`), surjectivity
  of the truncated positive-mode evaluation map `truncatedEval d B` implies surjectivity of
  $\Psi_{> 0}$ and kills $H^1(\mathbb{P}^1; \mathcal{E}(\Psi))$ over any commutative ring `R`
  (`subsingleton_laurentH1_upperTriangularTransition`); the composition
  `truncatedEval d B ∘ₗ h0ToBase d B` vanishes (`truncatedEval_comp_h0ToBase`); under the degree
  bound $B(\zeta)_m(\alpha) \neq 0 \implies m < d(\alpha)$, $H^0(\mathbb{P}^1; \mathcal{E}(\Psi))$
  splits canonically as $H^0(\mathbb{P}^1; \mathcal{E}(A)) \oplus \ker(\mathrm{truncatedEval})$
  (`upperTriangularH0Equiv`, `range_h0ToBase_eq_ker_truncatedEval`); when $B = 0$ and some
  $d(\alpha) \ge 2$, $H^1$ is nontrivial (`nontrivial_laurentH1_upperTriangularTransition_zero`).
* **Nodal tree attachment cohomology vanishing**:
  For nodal evaluation maps $\mathrm{ev}_0, \mathrm{ev}_T$, surjectivity of every tree evaluation
  $\mathrm{ev}_{T, j}$ implies surjectivity of `nodalGluingDiff ev₀ evT`, kills `nodalGluingCoker`,
  and forces $H^1$ of the attached nodal curve to vanish via the normalization exact sequence
  (`subsingleton_of_nodalGluingCoker_exact`, `subsingleton_of_nodalGluing_exact`).

## Main declarations

* `AlgebraicGeometry.LaurentBundle.extB`, `truncatedEval`, `upperTriangularTransition`, `h0ToBase`
* `AlgebraicGeometry.LaurentBundle.upperTriangularH0Equiv`, `range_h0ToBase_eq_ker_truncatedEval`
* `AlgebraicGeometry.LaurentBundle.surjective_posTransition_upperTriangularTransition`,
  `subsingleton_laurentH1_upperTriangularTransition`, `laurentH1UpperTriangularZeroEquiv`,
  `nontrivial_laurentH1_upperTriangularTransition_zero`,
  `card_obstruction_le_finrank_quotient_h0ToBase`
* `AlgebraicGeometry.LaurentBundle.nodalGluingDiff`, `nodalGluingH0`, `nodalGluingCoker`,
  `surjective_nodalGluingDiff`, `subsingleton_nodalGluingCoker`,
  `subsingleton_of_nodalGluingCoker_exact`, `subsingleton_of_nodalGluing_exact`
-/

@[expose] public section

namespace AlgebraicGeometry.LaurentBundle

/-! ### 1. Upper-Triangular Block-Extension Vanishing and Sharpness -/

section UpperTriangularHelpers

variable (R M₁ M₂ : Type*) [CommRing R] [AddCommGroup M₁] [AddCommGroup M₂]
  [Module R M₁] [Module R M₂]

/-- First-factor projection `(M₁ × M₂)[z] →ₗ[R] M₁[z]`. -/
noncomputable def fstPosChart : posChartSubmodule R (M₁ × M₂) →ₗ[R] posChartSubmodule R M₁ :=
  LinearMap.codRestrict (posChartSubmodule R M₁)
    ((Finsupp.mapRange.linearMap (LinearMap.fst R M₁ M₂)).comp
      (posChartSubmodule R (M₁ × M₂)).subtype)
    fun u ↦ (mem_posChartSubmodule_iff R M₁).mpr fun m hm ↦ by
      simp [(mem_posChartSubmodule_iff R (M₁ × M₂)).mp u.2 m hm]

/-- Second-factor projection `(M₁ × M₂)[z] →ₗ[R] M₂[z]`. -/
noncomputable def sndPosChart : posChartSubmodule R (M₁ × M₂) →ₗ[R] posChartSubmodule R M₂ :=
  LinearMap.codRestrict (posChartSubmodule R M₂)
    ((Finsupp.mapRange.linearMap (LinearMap.snd R M₁ M₂)).comp
      (posChartSubmodule R (M₁ × M₂)).subtype)
    fun u ↦ (mem_posChartSubmodule_iff R M₂).mpr fun m hm ↦ by
      simp [(mem_posChartSubmodule_iff R (M₁ × M₂)).mp u.2 m hm]

end UpperTriangularHelpers

/-- Direct-sum pairing `(ℤ →₀ M₁) → (ℤ →₀ M₂) → (ℤ →₀ (M₁ × M₂))`. -/
noncomputable def pairFinsupp {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁]
    [AddCommGroup M₂] [Module R M₁] [Module R M₂] (f₁ : ℤ →₀ M₁) (f₂ : ℤ →₀ M₂) :
    ℤ →₀ (M₁ × M₂) :=
  Finsupp.mapRange.linearMap (LinearMap.inl R M₁ M₂) f₁ +
    Finsupp.mapRange.linearMap (LinearMap.inr R M₁ M₂) f₂

@[simp]
lemma pairFinsupp_apply {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁] [AddCommGroup M₂]
    [Module R M₁] [Module R M₂] (f₁ : ℤ →₀ M₁) (f₂ : ℤ →₀ M₂) (m : ℤ) :
    pairFinsupp (R := R) f₁ f₂ m = (f₁ m, f₂ m) := by simp [pairFinsupp]

lemma pairFinsupp_mem_posChart {R M₁ M₂ : Type*} [CommRing R] [AddCommGroup M₁]
    [AddCommGroup M₂] [Module R M₁] [Module R M₂] (u₁ : posChartSubmodule R M₁)
    (u₂ : posChartSubmodule R M₂) :
    pairFinsupp (R := R) (u₁ : ℤ →₀ M₁) (u₂ : ℤ →₀ M₂) ∈ posChartSubmodule R (M₁ × M₂) :=
  (mem_posChartSubmodule_iff R (M₁ × M₂)).mpr fun m hm ↦ by
    simp [(mem_posChartSubmodule_iff R M₁).mp u₁.2 m hm,
      (mem_posChartSubmodule_iff R M₂).mp u₂.2 m hm]

section UpperTriangular

variable {R A V₂ : Type*} [CommRing R] [AddCommGroup V₂] [Module R V₂]

/-- $R[z]$-linear extension $B(z) \colon V_2[z] \to (A \to_0 R)[z, z^{-1}]$ via degree shifts. -/
noncomputable def extB (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) :
    posChartSubmodule R V₂ →ₗ[R] (ℤ →₀ (A →₀ R)) :=
  (Finsupp.lsum R fun n : ℤ ↦
    (Finsupp.domLCongr (intAddRightEquiv n)).toLinearMap.comp B).comp
    (posChartSubmodule R V₂).subtype

lemma extB_def (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) :
    extB B = (Finsupp.lsum R fun n : ℤ ↦
      (Finsupp.domLCongr (intAddRightEquiv n)).toLinearMap.comp B).comp
      (posChartSubmodule R V₂).subtype := rfl

lemma extB_apply (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) (u₂ : posChartSubmodule R V₂) (m : ℤ) (α : A) :
    extB B u₂ m α = ∑ n ∈ (u₂ : ℤ →₀ V₂).support, B ((u₂ : ℤ →₀ V₂) n) (m - n) α := by
  rw [extB_def, LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lsum_apply]
  have hsum : ((Finsupp.lapply (R := R) α).comp (Finsupp.lapply m))
      ((u₂ : ℤ →₀ V₂).sum fun n ζ ↦ Finsupp.domCongr (intAddRightEquiv n) (B ζ)) =
      ∑ n ∈ (u₂ : ℤ →₀ V₂).support, B ((u₂ : ℤ →₀ V₂) n) (m - n) α := by
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp
  exact hsum

@[simp]
lemma extB_single_zero (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) (ζ : V₂) :
    extB B ⟨Finsupp.single 0 ζ, single_mem_posChartSubmodule R V₂ le_rfl ζ⟩ = B ζ := by
  rw [extB_def, LinearMap.comp_apply, Submodule.subtype_apply, Finsupp.lsum_single,
    LinearMap.comp_apply]
  ext m α; simp

@[simp]
lemma extB_zero : extB (0 : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) = 0 := by ext u₂ m α; simp [extB_apply]

/-- Truncated positive-mode evaluation
$h \colon V_2 \to \bigoplus_{\alpha \in A} \bigoplus_{0 < k < d(\alpha)} R z^k e_\alpha$. -/
noncomputable def truncatedEval (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) :
    V₂ →ₗ[R] (LaurentObstructionIdx d →₀ R) := (projDiagObs R d).comp B

lemma truncatedEval_def (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) :
    truncatedEval d B = (projDiagObs R d).comp B := rfl

@[simp, grind =]
lemma truncatedEval_apply (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) (ζ : V₂)
    (idx : LaurentObstructionIdx d) :
    truncatedEval d B ζ idx = B ζ idx.1.2 idx.1.1 := projDiagObs_apply R d (B ζ) idx

/-- Upper-triangular block-extension transition map
$\Psi(u_1, u_2) = (A(z) u_1 + B(z) u_2,\; u_2)$ on $((A \to_0 R) \times V_2)[z]$. -/
noncomputable def upperTriangularTransition (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) :
    posChartSubmodule R ((A →₀ R) × V₂) →ₗ[R] (ℤ →₀ ((A →₀ R) × V₂)) :=
  (Finsupp.mapRange.linearMap (LinearMap.inl R (A →₀ R) V₂)).comp
      ((diagonalTransition R d).comp (fstPosChart R (A →₀ R) V₂) +
        (extB B).comp (sndPosChart R (A →₀ R) V₂)) +
    (Finsupp.mapRange.linearMap (LinearMap.inr R (A →₀ R) V₂)).comp
      ((posChartSubmodule R V₂).subtype.comp (sndPosChart R (A →₀ R) V₂))

lemma upperTriangularTransition_def (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) :
    upperTriangularTransition d B =
      (Finsupp.mapRange.linearMap (LinearMap.inl R (A →₀ R) V₂)).comp
          ((diagonalTransition R d).comp (fstPosChart R (A →₀ R) V₂) +
            (extB B).comp (sndPosChart R (A →₀ R) V₂)) +
        (Finsupp.mapRange.linearMap (LinearMap.inr R (A →₀ R) V₂)).comp
          ((posChartSubmodule R V₂).subtype.comp (sndPosChart R (A →₀ R) V₂)) := rfl

@[simp, grind =]
lemma upperTriangularTransition_apply_fst (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R)))
    (u : posChartSubmodule R ((A →₀ R) × V₂)) (m : ℤ) (α : A) :
    (upperTriangularTransition d B u m).1 α =
      ((u : ℤ →₀ ((A →₀ R) × V₂)) (m - d α)).1 α + extB B (sndPosChart R (A →₀ R) V₂ u) m α := by
  simp [upperTriangularTransition_def, fstPosChart]

@[simp, grind =]
lemma upperTriangularTransition_apply_snd (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R)))
    (u : posChartSubmodule R ((A →₀ R) × V₂)) (m : ℤ) :
    (upperTriangularTransition d B u m).2 = ((u : ℤ →₀ ((A →₀ R) × V₂)) m).2 := by
  simp [upperTriangularTransition_def, sndPosChart]

/-- Constant-term base projection $H^0(\mathbb{P}^1; \mathcal{E}(\Psi)) \to V_2$. -/
noncomputable def h0ToBase (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) :
    laurentH0 (upperTriangularTransition d B) →ₗ[R] V₂ :=
  (LinearMap.snd R (A →₀ R) V₂).comp ((Finsupp.lapply (0 : ℤ)).comp
    ((posChartSubmodule R ((A →₀ R) × V₂)).subtype.comp
      ((LinearMap.fst R _ _).comp (laurentH0 (upperTriangularTransition d B)).subtype)))

lemma h0ToBase_def (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R)))
    (s : laurentH0 (upperTriangularTransition d B)) :
    h0ToBase d B s = ((s.1.1 : ℤ →₀ ((A →₀ R) × V₂)) 0).2 := rfl

@[simp, grind =]
lemma h0ToBase_apply (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R)))
    (s : laurentH0 (upperTriangularTransition d B)) :
    h0ToBase d B s = ((s.1.1 : ℤ →₀ ((A →₀ R) × V₂)) 0).2 := rfl

/-- For every global section $s \in H^0(\mathcal{E}(\Psi))$, $u_2(m) = 0$ for all $m \neq 0$. -/
theorem laurentH0_snd_eq_zero_of_ne_zero {d : A → ℤ} {B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))}
    (s : laurentH0 (upperTriangularTransition d B)) {m : ℤ} (hm : m ≠ 0) :
    ((s.1.1 : ℤ →₀ ((A →₀ R) × V₂)) m).2 = 0 := by
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · rw [(mem_posChartSubmodule_iff R ((A →₀ R) × V₂)).mp s.1.1.2 m hneg]; rfl
  · have hsnd := congrArg Prod.snd (DFunLike.congr_fun ((mem_laurentH0 _).mp s.2) m)
    rw [(mem_negChartSubmodule_iff R ((A →₀ R) × V₂)).mp s.1.2.2 m hpos,
      upperTriangularTransition_apply_snd] at hsnd
    exact hsnd.symm

private lemma sndPosChart_eq_single_h0ToBase {d : A → ℤ} {B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))}
    (s : laurentH0 (upperTriangularTransition d B)) :
    sndPosChart R (A →₀ R) V₂ s.1.1 =
      ⟨Finsupp.single 0 (h0ToBase d B s), single_mem_posChartSubmodule R V₂ le_rfl _⟩ := by
  ext m; by_cases hm : m = 0
  · subst hm; simp [sndPosChart, h0ToBase_apply]
  · simp [sndPosChart, laurentH0_snd_eq_zero_of_ne_zero s hm, Finsupp.single_eq_of_ne hm]

/-- The composition `truncatedEval d B ∘ₗ h0ToBase d B` is identically zero. -/
theorem truncatedEval_comp_h0ToBase (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))) :
    (truncatedEval d B).comp (h0ToBase d B) = 0 := by
  ext s ⟨⟨α, k⟩, hk0, hkd⟩; dsimp only at hk0 hkd
  rw [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.zero_apply, truncatedEval_apply]
  have hfst := congrArg (fun p : (A →₀ R) × V₂ ↦ p.1 α)
    (DFunLike.congr_fun ((mem_laurentH0 _).mp s.2) k)
  rw [(mem_negChartSubmodule_iff R ((A →₀ R) × V₂)).mp s.1.2.2 k hk0,
    upperTriangularTransition_apply_fst, sndPosChart_eq_single_h0ToBase, extB_single_zero] at hfst
  have hu₁ := (mem_posChartSubmodule_iff R ((A →₀ R) × V₂)).mp s.1.1.2 (k - d α) (by omega)
  simpa [hu₁] using hfst.symm

lemma truncatedEval_h0ToBase_apply (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R)))
    (s : laurentH0 (upperTriangularTransition d B)) :
    truncatedEval d B (h0ToBase d B s) = 0 :=
  LinearMap.congr_fun (truncatedEval_comp_h0ToBase d B) s

/-- Constant-term base projection maps $H^0(\mathcal{E}(\Psi))$ into
$\ker(\mathrm{truncatedEval})$. -/
theorem h0ToBase_mem_ker_truncatedEval (d : A → ℤ) (B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R)))
    (s : laurentH0 (upperTriangularTransition d B)) :
    h0ToBase d B s ∈ LinearMap.ker (truncatedEval d B) :=
  LinearMap.mem_ker.mpr (truncatedEval_h0ToBase_apply d B s)

/-- Under $B(\zeta)_m(\alpha) \neq 0 \implies m < d(\alpha)$, $H^0(\mathbb{P}^1; \mathcal{E}(\Psi))$
splits canonically as $H^0(\mathcal{E}(A)) \oplus \ker(\mathrm{truncatedEval}\ d\ B)$. -/
noncomputable def upperTriangularH0Equiv {d : A → ℤ} {B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))}
    (hB : ∀ (ζ : V₂) (m : ℤ) (α : A), B ζ m α ≠ 0 → m < d α) :
    laurentH0 (upperTriangularTransition d B) ≃ₗ[R]
      laurentH0 (diagonalTransition R d) × LinearMap.ker (truncatedEval d B) :=
  (laurentH0EquivKerPos (upperTriangularTransition d B)).trans <|
    ({ toFun u :=
        (⟨fstPosChart R (A →₀ R) V₂ u.1, by
            let s := (laurentH0EquivKerPos (upperTriangularTransition d B)).symm u
            have hsnd := sndPosChart_eq_single_h0ToBase s
            rw [LinearMap.mem_ker]; refine Subtype.ext (Finsupp.ext fun m ↦ ?_)
            rw [posTransition_apply, coe_projStrictPos_apply, Submodule.coe_zero,
              Finsupp.zero_apply, ite_eq_right_iff]
            intro hm; ext α; by_cases hmd : m < d α
            · have h0 := (mem_posChartSubmodule_iff R ((A →₀ R) × V₂)).mp u.1.2 (m - d α) (by omega)
              simp [fstPosChart, h0]
            · have hB0 : B (((u.1 : ℤ →₀ ((A →₀ R) × V₂)) 0).2) m α = 0 := by
                by_contra hne; exact hmd (hB _ m α hne)
              have hker := congrArg (fun g : strictPosSubmodule R ((A →₀ R) × V₂) ↦
                ((g : ℤ →₀ ((A →₀ R) × V₂)) m).1 α) (LinearMap.mem_ker.mp u.2)
              simp only [posTransition_apply, coe_projStrictPos_apply, hm, ↓reduceIte,
                upperTriangularTransition_apply_fst, Submodule.coe_zero, Finsupp.zero_apply,
                Prod.fst_zero] at hker
              change ((u.1 : ℤ →₀ ((A →₀ R) × V₂)) (m - d α)).1 α +
                extB B (sndPosChart R (A →₀ R) V₂ s.1.1) m α = 0 at hker
              rw [hsnd, extB_single_zero, h0ToBase_apply] at hker
              have hs0 : ((s.1.1 : ℤ →₀ ((A →₀ R) × V₂)) 0).2 =
                ((u.1 : ℤ →₀ ((A →₀ R) × V₂)) 0).2 := by
                simp [s]
              rw [hs0, hB0, add_zero] at hker; simpa [fstPosChart] using hker⟩,
          ⟨((u.1 : ℤ →₀ ((A →₀ R) × V₂)) 0).2,
            h0ToBase_mem_ker_truncatedEval d B
              ((laurentH0EquivKerPos (upperTriangularTransition d B)).symm u)⟩)
       invFun p :=
        ⟨⟨pairFinsupp (R := R) (p.1.1 : ℤ →₀ (A →₀ R)) (Finsupp.single 0 p.2.1),
            pairFinsupp_mem_posChart p.1.1 ⟨Finsupp.single 0 p.2.1,
              single_mem_posChartSubmodule R V₂ le_rfl p.2.1⟩⟩, by
          rw [LinearMap.mem_ker]; refine Subtype.ext (Finsupp.ext fun m ↦ ?_)
          rw [posTransition_apply, coe_projStrictPos_apply, Submodule.coe_zero,
            Finsupp.zero_apply, ite_eq_right_iff]
          intro hm; refine Prod.ext ?_ ?_
          · ext α
            have hsndPair : sndPosChart R (A →₀ R) V₂
                ⟨pairFinsupp (R := R) (p.1.1 : ℤ →₀ (A →₀ R)) (Finsupp.single 0 p.2.1),
                  pairFinsupp_mem_posChart p.1.1 ⟨Finsupp.single 0 p.2.1,
                    single_mem_posChartSubmodule R V₂ le_rfl p.2.1⟩⟩ =
                ⟨Finsupp.single 0 p.2.1, single_mem_posChartSubmodule R V₂ le_rfl p.2.1⟩ := by
              ext n; simp [sndPosChart]
            rw [upperTriangularTransition_apply_fst, hsndPair, extB_single_zero, pairFinsupp_apply]
            dsimp only [Finsupp.zero_apply, Prod.fst_zero]
            by_cases hmd : m < d α
            · have hu₁ := (mem_posChartSubmodule_iff R (A →₀ R)).mp p.1.1.2 (m - d α) (by omega)
              have hp2 := DFunLike.congr_fun (LinearMap.mem_ker.mp p.2.2) ⟨(α, m), hm, hmd⟩
              rw [truncatedEval_apply, Finsupp.zero_apply] at hp2
              rw [hu₁, Finsupp.zero_apply, zero_add]; exact hp2
            · have hB0 : B p.2.1 m α = 0 := by by_contra hne; exact hmd (hB p.2.1 m α hne)
              have hp1 := congrArg (fun g : strictPosSubmodule R (A →₀ R) ↦
                (g : ℤ →₀ (A →₀ R)) m α) (LinearMap.mem_ker.mp p.1.2)
              simp only [posTransition_apply, coe_projStrictPos_apply, hm, ↓reduceIte,
                diagonalTransition_apply, Submodule.coe_zero, Finsupp.zero_apply] at hp1
              simp [hp1, hB0]
          · rw [upperTriangularTransition_apply_snd, pairFinsupp_apply,
              Finsupp.single_eq_of_ne (by omega)]; rfl⟩
       map_add' x y := Prod.ext (Subtype.ext (map_add (fstPosChart R (A →₀ R) V₂) x.1 y.1)) rfl
       map_smul' c x := Prod.ext (Subtype.ext (map_smul (fstPosChart R (A →₀ R) V₂) c x.1)) rfl
       left_inv u := by
         let s := (laurentH0EquivKerPos (upperTriangularTransition d B)).symm u
         refine Subtype.ext (Subtype.ext (Finsupp.ext fun m ↦ Prod.ext (by simp [fstPosChart]) ?_))
         by_cases hm : m = 0
         · subst hm; simp
         · have h0 : ((u.1 : ℤ →₀ ((A →₀ R) × V₂)) m).2 = 0 := by
             simpa [s] using laurentH0_snd_eq_zero_of_ne_zero s hm
           simp [Finsupp.single_eq_of_ne hm, h0]
       right_inv p := Prod.ext (by ext m α; simp [fstPosChart]) (by ext : 1; simp) } :
      LinearMap.ker (posTransition (upperTriangularTransition d B)) ≃ₗ[R]
        LinearMap.ker (posTransition (diagonalTransition R d)) ×
          LinearMap.ker (truncatedEval d B)).trans
    ((laurentH0EquivKerPos (diagonalTransition R d)).symm.prodCongr (LinearEquiv.refl R _))

/-- Under $B(\zeta)_m(\alpha) \neq 0 \implies m < d(\alpha)$, `range (h0ToBase d B) = ker h`. -/
theorem range_h0ToBase_eq_ker_truncatedEval {d : A → ℤ} {B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))}
    (hB : ∀ (ζ : V₂) (m : ℤ) (α : A), B ζ m α ≠ 0 → m < d α) :
    LinearMap.range (h0ToBase d B) = LinearMap.ker (truncatedEval d B) := by
  refine le_antisymm ?_ fun ζ hζ ↦ ⟨(upperTriangularH0Equiv hB).symm (0, ⟨ζ, hζ⟩), ?_⟩
  · rintro _ ⟨s, rfl⟩; exact h0ToBase_mem_ker_truncatedEval d B s
  · dsimp only [upperTriangularH0Equiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
      LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm, LinearEquiv.refl_symm,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, h0ToBase_apply]
    simp

/-- Over any commutative ring `R`, surjectivity of `truncatedEval d B` implies surjectivity of
$\Psi_{> 0}$ for `upperTriangularTransition d B`. -/
theorem surjective_posTransition_upperTriangularTransition {d : A → ℤ}
    {B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))} (hsurj : Function.Surjective (truncatedEval d B)) :
    Function.Surjective (posTransition (upperTriangularTransition d B)) := by
  intro g
  let u₂Pos : posChartSubmodule R V₂ :=
    ⟨Finsupp.mapRange.linearMap (LinearMap.snd R (A →₀ R) V₂) (g : ℤ →₀ ((A →₀ R) × V₂)),
      (mem_posChartSubmodule_iff R V₂).mpr fun m hm ↦ by
        simp [(mem_strictPosSubmodule_iff R ((A →₀ R) × V₂)).mp g.2 m (le_of_lt hm)]⟩
  let g₁ : ℤ →₀ (A →₀ R) :=
    Finsupp.mapRange.linearMap (LinearMap.fst R (A →₀ R) V₂) (g : ℤ →₀ ((A →₀ R) × V₂)) -
      extB B u₂Pos
  obtain ⟨ζ, hζ⟩ := hsurj (projDiagObs R d g₁)
  let rem := projStrictPos R (A →₀ R) (g₁ - B ζ)
  have hremHigh : ∀ (m : ℤ) (α : A), m < d α → (rem : ℤ →₀ (A →₀ R)) m α = 0 := fun m α hmd ↦ by
    rw [coe_projStrictPos_apply]; by_cases hm0 : 0 < m
    · have hζidx : B ζ m α = g₁ m α := by
        simpa only [truncatedEval_apply, projDiagObs_apply] using
          DFunLike.congr_fun hζ ⟨(α, m), hm0, hmd⟩
      simp [hm0, hζidx]
    · simp [hm0]
  let u₁ := invDiagShiftPos R d rem hremHigh
  let u₂ : posChartSubmodule R V₂ :=
    ⟨Finsupp.single 0 ζ, single_mem_posChartSubmodule R V₂ le_rfl ζ⟩ + u₂Pos
  refine ⟨⟨pairFinsupp (R := R) (u₁ : ℤ →₀ (A →₀ R)) (u₂ : ℤ →₀ V₂),
      pairFinsupp_mem_posChart u₁ u₂⟩, Subtype.ext (Finsupp.ext fun m ↦ ?_)⟩
  rw [posTransition_apply, coe_projStrictPos_apply]; by_cases hm : 0 < m
  · simp only [hm, ↓reduceIte]; refine Prod.ext ?_ ?_
    · ext α
      have hsndPair : sndPosChart R (A →₀ R) V₂
          ⟨pairFinsupp (R := R) (u₁ : ℤ →₀ (A →₀ R)) (u₂ : ℤ →₀ V₂),
            pairFinsupp_mem_posChart u₁ u₂⟩ = u₂ := by ext n; simp [sndPosChart]
      rw [upperTriangularTransition_apply_fst, hsndPair, pairFinsupp_apply]; dsimp only
      have hu₁ : (u₁ : ℤ →₀ (A →₀ R)) (m - d α) α = (rem : ℤ →₀ (A →₀ R)) m α := by
        rw [← diagonalTransition_apply R d u₁ m α,
          diagonalTransition_invDiagShiftPos R d rem hremHigh]
      have hext : extB B u₂ m α = B ζ m α + extB B u₂Pos m α := by
        change extB B (⟨Finsupp.single 0 ζ, single_mem_posChartSubmodule R V₂ le_rfl ζ⟩ + u₂Pos)
          m α = _; rw [map_add, extB_single_zero]; rfl
      have hrem : (rem : ℤ →₀ (A →₀ R)) m α =
          ((g : ℤ →₀ ((A →₀ R) × V₂)) m).1 α - extB B u₂Pos m α - B ζ m α := by simp [rem, hm, g₁]
      rw [hu₁, hext, hrem]; ring
    · rw [upperTriangularTransition_apply_snd, pairFinsupp_apply]
      change Finsupp.single 0 ζ m + ((g : ℤ →₀ ((A →₀ R) × V₂)) m).2 =
        ((g : ℤ →₀ ((A →₀ R) × V₂)) m).2
      rw [Finsupp.single_eq_of_ne (by omega), zero_add]
  · simp [hm, (mem_strictPosSubmodule_iff R ((A →₀ R) × V₂)).mp g.2 m (not_lt.mp hm)]

/-- Over any commutative ring `R`, surjectivity of `truncatedEval d B` kills
$H^1(\mathbb{P}^1; \mathcal{E}(\Psi))$. -/
theorem subsingleton_laurentH1_upperTriangularTransition {d : A → ℤ}
    {B : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))} (hsurj : Function.Surjective (truncatedEval d B)) :
    Subsingleton (laurentH1 (upperTriangularTransition d B)) :=
  (subsingleton_laurentH1_iff_surjective_posTransition _).mpr
    (surjective_posTransition_upperTriangularTransition hsurj)

/-- When $B = 0$, $H^1(\mathbb{P}^1; \mathcal{E}(\Psi)) \simeq_R
(\mathrm{LaurentObstructionIdx}(d) \to_0 R)$. -/
noncomputable def laurentH1UpperTriangularZeroEquiv (d : A → ℤ) :
    laurentH1 (upperTriangularTransition d (0 : V₂ →ₗ[R] (ℤ →₀ (A →₀ R)))) ≃ₗ[R]
      (LaurentObstructionIdx d →₀ R) :=
  let zB : V₂ →ₗ[R] (ℤ →₀ (A →₀ R)) := 0
  let p := LinearMap.range (cechDiff (upperTriangularTransition d zB))
  { __ := Submodule.liftQ p
        ((projDiagObs R d).comp (Finsupp.mapRange.linearMap (LinearMap.fst R (A →₀ R) V₂)))
        (by
          rintro _ ⟨⟨s₀, sNeg⟩, rfl⟩; rw [LinearMap.mem_ker]; ext ⟨⟨α, k⟩, hk0, hkd⟩
          dsimp only at hk0 hkd
          simp only [LinearMap.comp_apply, projDiagObs_apply, Finsupp.mapRange.linearMap_apply,
            Finsupp.mapRange_apply, LinearMap.fst_apply, cechDiff_apply, Finsupp.sub_apply,
            Prod.fst_sub, Finsupp.zero_apply,
            (mem_negChartSubmodule_iff R ((A →₀ R) × V₂)).mp sNeg.2 k hk0, Prod.fst_zero,
            upperTriangularTransition_apply_fst, zB, extB_zero, LinearMap.zero_apply]
          have hs₀ := (mem_posChartSubmodule_iff R ((A →₀ R) × V₂)).mp s₀.2 (k - d α) (by omega)
          simp [hs₀])
    invFun := (Submodule.mkQ p).comp
      ((Finsupp.mapRange.linearMap (LinearMap.inl R (A →₀ R) V₂)).comp (liftDiagObs R d))
    left_inv q := by
      refine Submodule.Quotient.induction_on p q fun f ↦ ?_
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
      let Δ : ℤ →₀ ((A →₀ R) × V₂) :=
        Finsupp.mapRange.linearMap (LinearMap.inl R (A →₀ R) V₂)
          (liftDiagObs R d (projDiagObs R d
            (Finsupp.mapRange.linearMap (LinearMap.fst R (A →₀ R) V₂) f))) - f
      let g := projStrictPos R ((A →₀ R) × V₂) Δ
      have hg₁Mem : Finsupp.mapRange.linearMap (LinearMap.fst R (A →₀ R) V₂)
          (g : ℤ →₀ ((A →₀ R) × V₂)) ∈ strictPosSubmodule R (A →₀ R) :=
        (mem_strictPosSubmodule_iff R (A →₀ R)).mpr fun m hm ↦ by
          simp [(mem_strictPosSubmodule_iff R ((A →₀ R) × V₂)).mp g.2 m hm]
      let g₁ : strictPosSubmodule R (A →₀ R) := ⟨_, hg₁Mem⟩
      have hg₁High : ∀ (m : ℤ) (α : A), m < d α → (g₁ : ℤ →₀ (A →₀ R)) m α = 0 :=
        fun m α hmd ↦ by
          change ((projStrictPos R ((A →₀ R) × V₂) Δ : ℤ →₀ ((A →₀ R) × V₂)) m).1 α = 0
          rw [coe_projStrictPos_apply]; by_cases hm0 : 0 < m
          · have hmem : 0 < m ∧ m < d α := ⟨hm0, hmd⟩
            simp [hm0, Δ, hmem]
          · simp [hm0]
      let u₁ := invDiagShiftPos R d g₁ hg₁High
      have hg₂Mem : Finsupp.mapRange.linearMap (LinearMap.snd R (A →₀ R) V₂)
          (g : ℤ →₀ ((A →₀ R) × V₂)) ∈ posChartSubmodule R V₂ :=
        (mem_posChartSubmodule_iff R V₂).mpr fun m hm ↦ by
          simp [(mem_strictPosSubmodule_iff R ((A →₀ R) × V₂)).mp g.2 m (le_of_lt hm)]
      let u₂ : posChartSubmodule R V₂ := ⟨_, hg₂Mem⟩
      refine ⟨(⟨pairFinsupp (R := R) (-u₁ : ℤ →₀ (A →₀ R)) (-u₂ : ℤ →₀ V₂),
          pairFinsupp_mem_posChart (-u₁) (-u₂)⟩, projNegChart R ((A →₀ R) × V₂) Δ), ?_⟩
      have hψ : upperTriangularTransition d zB
          ⟨pairFinsupp (R := R) (-u₁ : ℤ →₀ (A →₀ R)) (-u₂ : ℤ →₀ V₂),
            pairFinsupp_mem_posChart (-u₁) (-u₂)⟩ = -(g : ℤ →₀ ((A →₀ R) × V₂)) := by
        ext m : 1; refine Prod.ext ?_ ?_
        · ext α
          rw [upperTriangularTransition_apply_fst, pairFinsupp_apply]
          simp only [zB, extB_zero, LinearMap.zero_apply, Finsupp.zero_apply, add_zero,
            Finsupp.neg_apply, Prod.fst_neg]
          have hu₁ := congrArg (fun x : ℤ →₀ (A →₀ R) ↦ x m α)
            (diagonalTransition_invDiagShiftPos R d g₁ hg₁High)
          rw [diagonalTransition_apply] at hu₁
          exact neg_inj.mpr hu₁
        · rw [upperTriangularTransition_apply_snd, pairFinsupp_apply]; rfl
      change cechDiff (upperTriangularTransition d zB) _ = Δ
      rw [cechDiff_apply, hψ, sub_neg_eq_add]
      exact coe_projNegChart_add_coe_projStrictPos R ((A →₀ R) × V₂) Δ
    right_inv w := by
      ext j
      simp [LinearMap.comp_apply, Submodule.liftQ_apply, Submodule.mkQ_apply, j.2] }

/-- Sharpness of upper-triangular vanishing: when $B = 0$ over nontrivial `R` and some weight
satisfies $2 \le d(\alpha)$, $H^1(\mathbb{P}^1; \mathcal{E}(\Psi))$ is nontrivial. -/
theorem nontrivial_laurentH1_upperTriangularTransition_zero [Nontrivial R] {d : A → ℤ}
    (hd : ∃ α : A, 2 ≤ d α) :
    Nontrivial (laurentH1 (upperTriangularTransition d (0 : V₂ →ₗ[R] (ℤ →₀ (A →₀ R))))) := by
  obtain ⟨α, hα⟩ := hd
  let e := laurentH1UpperTriangularZeroEquiv (R := R) (V₂ := V₂) d
  let idx : LaurentObstructionIdx d := ⟨(α, 1), by dsimp; omega⟩
  refine ⟨e.symm 0, e.symm (Finsupp.single idx 1), fun h ↦ ?_⟩
  have h1 := DFunLike.congr_fun (e.symm.injective h) idx
  simp only [Finsupp.zero_apply, Finsupp.single_eq_same] at h1; exact zero_ne_one h1

end UpperTriangular

section UpperTriangularFinrank

/-- Over a field `K` with `A` finite and `V₂` finite-dimensional, surjectivity of
`truncatedEval d B` implies `#(LaurentObstructionIdx d) ≤ finrank K (V₂ ⧸ range (h0ToBase d B))`. -/
theorem card_obstruction_le_finrank_quotient_h0ToBase {K A V₂ : Type*} [Field K] [Fintype A]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂] {d : A → ℤ}
    {B : V₂ →ₗ[K] (ℤ →₀ (A →₀ K))} (hsurj : Function.Surjective (truncatedEval d B)) :
    Fintype.card (LaurentObstructionIdx d) ≤
      Module.finrank K (V₂ ⧸ LinearMap.range (h0ToBase d B)) := by
  have hle : LinearMap.range (h0ToBase d B) ≤ LinearMap.ker (truncatedEval d B) := by
    rintro _ ⟨s, rfl⟩; exact h0ToBase_mem_ker_truncatedEval d B s
  have hqSurj : Function.Surjective
      (Submodule.liftQ (LinearMap.range (h0ToBase d B)) (truncatedEval d B) hle) := fun w ↦ by
    obtain ⟨ζ, rfl⟩ := hsurj w; exact ⟨Submodule.Quotient.mk ζ, rfl⟩
  have hfin : Module.finrank K (LaurentObstructionIdx d →₀ K) =
      Fintype.card (LaurentObstructionIdx d) :=
    (Finsupp.linearEquivFunOnFinite K K (LaurentObstructionIdx d)).finrank_eq.trans
      (Module.finrank_pi K)
  exact hfin.symm.trans_le (LinearMap.finrank_le_finrank_of_surjective hqSurj)

end UpperTriangularFinrank

/-! ### 2. Nodal Tree Attachment Difference Map and Cohomology Vanishing -/

section NodalGluing

variable {R ι H0_0 H1_0 H1_total : Type*} {H0_T H1_T F : ι → Type*}
  [CommRing R] [AddCommGroup H0_0] [AddCommGroup H1_0] [AddCommGroup H1_total]
  [∀ j, AddCommGroup (H0_T j)] [∀ j, AddCommGroup (H1_T j)] [∀ j, AddCommGroup (F j)]
  [Module R H0_0] [Module R H1_0] [Module R H1_total]
  [∀ j, Module R (H0_T j)] [∀ j, Module R (H1_T j)] [∀ j, Module R (F j)]

/-- Nodal gluing difference map $\delta \colon H^0(C_0) \times \prod_j H^0(T_j) \to \prod_j F_j$. -/
def nodalGluingDiff (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) (evT : ∀ j : ι, H0_T j →ₗ[R] F j) :
    (H0_0 × (∀ j : ι, H0_T j)) →ₗ[R] (∀ j : ι, F j) :=
  LinearMap.pi fun j ↦
    (ev₀ j).comp (LinearMap.fst R H0_0 (∀ i : ι, H0_T i)) -
      (evT j).comp ((LinearMap.proj j).comp (LinearMap.snd R H0_0 (∀ i : ι, H0_T i)))

lemma nodalGluingDiff_def (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) (evT : ∀ j : ι, H0_T j →ₗ[R] F j) :
    nodalGluingDiff ev₀ evT = LinearMap.pi fun j ↦
      (ev₀ j).comp (LinearMap.fst R H0_0 (∀ i : ι, H0_T i)) -
        (evT j).comp ((LinearMap.proj j).comp (LinearMap.snd R H0_0 (∀ i : ι, H0_T i))) := rfl

@[simp, grind =]
lemma nodalGluingDiff_apply (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) (evT : ∀ j : ι, H0_T j →ₗ[R] F j)
    (s : H0_0 × (∀ j : ι, H0_T j)) (j : ι) :
    nodalGluingDiff ev₀ evT s j = ev₀ j s.1 - evT j (s.2 j) := rfl

/-- Global section kernel $\ker(\delta)$ of the nodal gluing difference map. -/
def nodalGluingH0 (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) (evT : ∀ j : ι, H0_T j →ₗ[R] F j) :
    Submodule R (H0_0 × (∀ j : ι, H0_T j)) := LinearMap.ker (nodalGluingDiff ev₀ evT)

lemma nodalGluingH0_def (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) (evT : ∀ j : ι, H0_T j →ₗ[R] F j) :
    nodalGluingH0 ev₀ evT = LinearMap.ker (nodalGluingDiff ev₀ evT) := rfl

@[simp, grind =]
lemma mem_nodalGluingH0 (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) (evT : ∀ j : ι, H0_T j →ₗ[R] F j)
    {s : H0_0 × (∀ j : ι, H0_T j)} :
    s ∈ nodalGluingH0 ev₀ evT ↔ ∀ j : ι, ev₀ j s.1 = evT j (s.2 j) := by
  simp [nodalGluingH0_def, LinearMap.mem_ker, funext_iff, sub_eq_zero]

/-- Cokernel $\mathrm{coker}(\delta)$ of the nodal gluing difference map. -/
abbrev nodalGluingCoker (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) (evT : ∀ j : ι, H0_T j →ₗ[R] F j) :
    Type _ := (∀ j : ι, F j) ⧸ LinearMap.range (nodalGluingDiff ev₀ evT)

lemma nodalGluingCoker_def (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) (evT : ∀ j : ι, H0_T j →ₗ[R] F j) :
    nodalGluingCoker ev₀ evT = ((∀ j : ι, F j) ⧸ LinearMap.range (nodalGluingDiff ev₀ evT)) := rfl

/-- Surjectivity of every $\mathrm{ev}_{T, j}$ implies surjectivity of `nodalGluingDiff ev₀ evT`. -/
theorem surjective_nodalGluingDiff (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j)
    {evT : ∀ j : ι, H0_T j →ₗ[R] F j} (hevT : ∀ j : ι, Function.Surjective (evT j)) :
    Function.Surjective (nodalGluingDiff ev₀ evT) := fun y ↦
  ⟨(0, fun j ↦ (hevT j (-y j)).choose), funext fun j ↦ by
    rw [nodalGluingDiff_apply, map_zero, zero_sub, (hevT j (-y j)).choose_spec, neg_neg]⟩

/-- Surjectivity of all tree evaluation maps $\mathrm{ev}_{T, j}$ kills `nodalGluingCoker`. -/
theorem subsingleton_nodalGluingCoker (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j)
    {evT : ∀ j : ι, H0_T j →ₗ[R] F j} (hevT : ∀ j : ι, Function.Surjective (evT j)) :
    Subsingleton (nodalGluingCoker ev₀ evT) :=
  subsingleton_of_forall_eq 0 fun q ↦ by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact (Submodule.Quotient.mk_eq_zero _).mpr (surjective_nodalGluingDiff ev₀ hevT y)

/-- Nodal attachment $H^1$ vanishing via the cokernel exact sequence. -/
theorem subsingleton_of_nodalGluingCoker_exact [Subsingleton H1_0] [∀ j, Subsingleton (H1_T j)]
    (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) {evT : ∀ j : ι, H0_T j →ₗ[R] F j}
    (hevT : ∀ j : ι, Function.Surjective (evT j))
    (connect : nodalGluingCoker ev₀ evT →ₗ[R] H1_total)
    (res : H1_total →ₗ[R] H1_0 × (∀ j : ι, H1_T j))
    (hexact : Function.Exact connect res) : Subsingleton H1_total := by
  have hcoker : Subsingleton (nodalGluingCoker ev₀ evT) := subsingleton_nodalGluingCoker ev₀ hevT
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨q, rfl⟩ := (hexact x).mp (Subsingleton.elim (res x) 0)
  rw [Subsingleton.elim q 0, map_zero]

/-- Nodal attachment $H^1$ vanishing directly from a 4-term normalization exact sequence. -/
theorem subsingleton_of_nodalGluing_exact [Subsingleton H1_0] [∀ j, Subsingleton (H1_T j)]
    (ev₀ : ∀ j : ι, H0_0 →ₗ[R] F j) {evT : ∀ j : ι, H0_T j →ₗ[R] F j}
    (hevT : ∀ j : ι, Function.Surjective (evT j))
    (connect : (∀ j : ι, F j) →ₗ[R] H1_total)
    (res : H1_total →ₗ[R] H1_0 × (∀ j : ι, H1_T j))
    (hconn : Function.Exact (nodalGluingDiff ev₀ evT) connect)
    (hexact : Function.Exact connect res) : Subsingleton H1_total :=
  subsingleton_of_forall_eq 0 fun x ↦ by
    obtain ⟨y, rfl⟩ := (hexact x).mp (Subsingleton.elim (res x) 0)
    exact (hconn y).mpr (surjective_nodalGluingDiff ev₀ hevT y)

end NodalGluing

/-! ### 3. Non-Vacuity and Sharpness Witnesses on `Bool` over `ℤ` -/

section Witnesses

/-- Over `ℤ` on `Bool`, `B = 0` yields nontrivial $H^1$ for `boolMixedWeight`. -/
theorem nontrivial_laurentH1_boolMixedWeight_zero :
    Nontrivial
      (laurentH1
        (upperTriangularTransition boolMixedWeight (0 : (Bool →₀ ℤ) →ₗ[ℤ] (ℤ →₀ (Bool →₀ ℤ))))) :=
  nontrivial_laurentH1_upperTriangularTransition_zero ⟨false, by simp⟩

/-- Active `ℤ`-linear off-diagonal extension on `V₂ = Bool →₀ ℤ` sending `e_false ↦ z^1 e_false`
and `e_true ↦ z^2 e_false`. -/
noncomputable def boolMixedActiveExt : (Bool →₀ ℤ) →ₗ[ℤ] (ℤ →₀ (Bool →₀ ℤ)) :=
  (Finsupp.lsingle (1 : ℤ)).comp ((Finsupp.lsingle false).comp (Finsupp.lapply false)) +
    (Finsupp.lsingle (2 : ℤ)).comp ((Finsupp.lsingle false).comp (Finsupp.lapply true))

@[simp]
lemma boolMixedActiveExt_apply (v : Bool →₀ ℤ) (m : ℤ) (α : Bool) :
    boolMixedActiveExt v m α =
      if α = false then (if m = 1 then v false else 0) + (if m = 2 then v true else 0) else 0 := by
  simp only [boolMixedActiveExt, LinearMap.add_apply, LinearMap.comp_apply, Finsupp.lsingle_apply,
    Finsupp.lapply_apply, Finsupp.add_apply]
  cases α <;> by_cases hm1 : m = 1 <;> by_cases hm2 : m = 2 <;>
    simp [hm1, hm2, eq_comm]

/-- Every nonzero coefficient of `boolMixedActiveExt` satisfies
$m < \mathrm{boolMixedWeight}(\alpha)$. -/
theorem boolMixedActiveExt_deg_lt (v : Bool →₀ ℤ) (m : ℤ) (α : Bool)
    (hne : boolMixedActiveExt v m α ≠ 0) : m < boolMixedWeight α := by
  rw [boolMixedActiveExt_apply] at hne
  cases α
  · simp only [↓reduceIte] at hne
    by_cases hm1 : m = 1
    · simp [hm1]
    · by_cases hm2 : m = 2
      · simp [hm2]
      · exact False.elim (hne (by simp [hm1, hm2]))
  · exact False.elim (hne (by simp))

/-- `boolMixedActiveExt` induces a surjective `truncatedEval` onto both obstruction modes over
`ℤ`. -/
theorem surjective_truncatedEval_boolMixedActiveExt :
    Function.Surjective (truncatedEval boolMixedWeight boolMixedActiveExt) := by
  intro w
  let idx₁ : LaurentObstructionIdx boolMixedWeight := ⟨(false, 1), by simp⟩
  let idx₂ : LaurentObstructionIdx boolMixedWeight := ⟨(false, 2), by simp⟩
  refine ⟨Finsupp.single false (w idx₁) + Finsupp.single true (w idx₂), ?_⟩
  ext ⟨⟨α, k⟩, hk0, hkd⟩; dsimp only at hk0 hkd
  cases α
  · rw [boolMixedWeight_false] at hkd
    have hk12 : k = 1 ∨ k = 2 := by omega
    rcases hk12 with rfl | rfl <;> [simp [idx₁]; simp [idx₂]]
  · rw [boolMixedWeight_true] at hkd; omega

/-- Over `ℤ` on `Bool`, `boolMixedActiveExt` kills $H^1(\mathbb{P}^1; \mathcal{E}(\Psi))$. -/
theorem subsingleton_laurentH1_boolMixedActiveExt :
    Subsingleton (laurentH1 (upperTriangularTransition boolMixedWeight boolMixedActiveExt)) :=
  subsingleton_laurentH1_upperTriangularTransition surjective_truncatedEval_boolMixedActiveExt

/-- Nontrivial nodal gluing witness on `Bool` over `ℤ` with fiber `ℤ` at both attachment nodes. -/
theorem surjective_nodalGluingDiff_boolWitness :
    Function.Surjective
      (nodalGluingDiff
        (fun b : Bool ↦ if b then LinearMap.fst ℤ ℤ ℤ else LinearMap.snd ℤ ℤ ℤ)
        (fun _ : Bool ↦ LinearMap.fst ℤ ℤ ℤ)) :=
  surjective_nodalGluingDiff _ fun _ y ↦ ⟨(y, 0), rfl⟩

end Witnesses

end AlgebraicGeometry.LaurentBundle
