module

public import PaperLib.NumericalAnalysis.ModelReduction.PortHamiltonian
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Weighted Logarithmic Lipschitz Constants and Regularized Norm Gronwall Inequalities

Finite-dimensional weighted $Q$-Lipschitz constants, Söderlind's (2006) weighted $Q$-logarithmic
(one-sided) Lipschitz constants, exponential Gronwall amplification factors, interval-integral
Cauchy--Schwarz inequality, and the regularized differential norm Gronwall inequality obtained via
smooth $\varepsilon$-regularization $\sqrt{\|e(\tau)\|_Q^2 + \varepsilon^2}$.

## Main declarations

- **Weighted $Q$-Lipschitz constants**: `Matrix.IsQLipschitzWith`, `Matrix.IsQLipschitz`,
  `Matrix.qLipschitzConst`, `Matrix.qLipschitzConst_nonneg`,
  `Matrix.IsQLipschitz.bddAbove_qLipschitzSet`, `Matrix.IsQLipschitz.qNorm_sub_le_qLipschitzConst`,
  `Matrix.IsQLipschitz.qLipschitzConst_le_iff`, `Matrix.isQLipschitz_mulVec`,
  `Matrix.qLipschitzConst_mulVec_le`, `Matrix.qLipschitzConst_mulVec_eq`,
  `Matrix.IsQLipschitz.comp`, `Matrix.IsQLipschitz.qLipschitzConst_comp_le`,
  `Matrix.IsQLipschitz.mulVec_comp`, `Matrix.IsQLipschitz.qLipschitzConst_mulVec_comp_le`,
  `Matrix.IsQLipschitz.add`, `Matrix.IsQLipschitz.qLipschitzConst_add_le`.
- **Weighted $Q$-logarithmic Lipschitz constants**: `Matrix.qLogLipschitzConst`,
  `Matrix.IsQLipschitz.bddAbove_qLogLipschitzSet`,
  `Matrix.IsQLipschitz.qInner_sub_le_qLogLipschitzConst`,
  `Matrix.IsQLipschitz.qLogLipschitzConst_le_iff`,
  `Matrix.IsQLipschitz.neg_qLipschitzConst_le_qLogLipschitzConst`,
  `Matrix.IsQLipschitz.qLogLipschitzConst_le_qLipschitzConst`,
  `Matrix.IsQLipschitz.abs_qLogLipschitzConst_le`, `Matrix.qLogLipschitzConst_add_le`,
  `Matrix.qLogLipschitzConst_smul_of_nonneg`, `Matrix.qLogLipschitzConst_add_smul_id_add_const`,
  `Matrix.abs_qLogLipschitzConst_sub_le`, `Matrix.IsQOrthonormal.qLogLipschitzConst_galerkin_le`.
- **Gronwall factors & Cauchy--Schwarz**: `Matrix.gronwallExpInt`, `Matrix.gronwallCAlpha`,
  `Matrix.gronwallCapCAlpha`, `Matrix.intervalIntegral_mul_le_sqrt_mul_sqrt`.
- **Regularized differential norm Gronwall inequalities**:
  `Matrix.qNorm_le_gronwall_of_qInner_deriv_le`,
  `Matrix.qNorm_one_le_gronwall_of_dotProduct_deriv_le`,
  `Matrix.qNorm_one_le_mul_gronwallExpInt_of_dotProduct_deriv_le`,
  `Matrix.integral_qNormSq_one_le_of_dotProduct_deriv_le`,
  `Matrix.qNorm_sub_le_gronwall_of_qLogLipschitzConst`.
- **Witnesses**: `Matrix.qLogLipschitzConst_neg_witness_fin_two`,
  `Matrix.not_isQLipschitz_witness_fin_two`, `Matrix.gronwall_ode_sharpness_witness_fin_two`.
-/

public section

open MeasureTheory (volume)
open intervalIntegral
open scoped Matrix

namespace Matrix

/-! ### 1. Weighted $Q$-Lipschitz Constants -/

section WeightedQLipschitz

variable {n : Type*} [Fintype n]

/-- A map `F : (n → ℝ) → (n → ℝ)` is $Q$-Lipschitz with constant `L ≥ 0` if
$\|F(u) - F(v)\|_Q \le L \|u - v\|_Q$ for all $u, v$. -/
def IsQLipschitzWith (Q : Matrix n n ℝ) (L : ℝ) (F : (n → ℝ) → (n → ℝ)) : Prop :=
  0 ≤ L ∧ ∀ u v : n → ℝ, qNorm Q (F u - F v) ≤ L * qNorm Q (u - v)

@[simp, grind =] theorem isQLipschitzWith_iff {Q : Matrix n n ℝ} {L : ℝ} {F : (n → ℝ) → (n → ℝ)} :
    IsQLipschitzWith Q L F ↔
      0 ≤ L ∧ ∀ u v : n → ℝ, qNorm Q (F u - F v) ≤ L * qNorm Q (u - v) := Iff.rfl

/-- A map `F : (n → ℝ) → (n → ℝ)` is $Q$-Lipschitz if it admits some constant `L ≥ 0`. -/
def IsQLipschitz (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) : Prop :=
  ∃ L : ℝ, IsQLipschitzWith Q L F

@[simp, grind =] theorem isQLipschitz_iff {Q : Matrix n n ℝ} {F : (n → ℝ) → (n → ℝ)} :
    IsQLipschitz Q F ↔ ∃ L : ℝ, IsQLipschitzWith Q L F := Iff.rfl

/-- Any witness `IsQLipschitzWith Q L F` implies `IsQLipschitz Q F`. -/
theorem IsQLipschitzWith.isQLipschitz {Q : Matrix n n ℝ} {L : ℝ} {F : (n → ℝ) → (n → ℝ)}
    (h : IsQLipschitzWith Q L F) : IsQLipschitz Q F := ⟨L, h⟩

/-- The weighted $Q$-Lipschitz constant
$L_Q(F) = \sup (\{0\} \cup \{ \|F(u) - F(v)\|_Q / \|u - v\|_Q : u \ne v \})$. -/
noncomputable def qLipschitzConst (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) : ℝ :=
  sSup {c : ℝ | c = 0 ∨ ∃ u v : n → ℝ, u ≠ v ∧ c = qNorm Q (F u - F v) / qNorm Q (u - v)}

/-- Unfolded definition of `Matrix.qLipschitzConst`. -/
theorem qLipschitzConst_def (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) :
    qLipschitzConst Q F =
      sSup {c : ℝ | c = 0 ∨ ∃ u v : n → ℝ, u ≠ v ∧ c = qNorm Q (F u - F v) / qNorm Q (u - v)} := by
  rfl

private lemma qLipschitzSet_le {Q : Matrix n n ℝ} {L : ℝ} {F : (n → ℝ) → (n → ℝ)}
    (hFL : IsQLipschitzWith Q L F) {c : ℝ}
    (hc : c ∈ {c : ℝ | c = 0 ∨ ∃ u v : n → ℝ, u ≠ v ∧ c = qNorm Q (F u - F v) / qNorm Q (u - v)}) :
    c ≤ L := by
  rcases hc with rfl | ⟨u, v, _, rfl⟩
  · exact hFL.1
  · by_cases h0 : qNorm Q (u - v) = 0
    · rw [h0, div_zero]; exact hFL.1
    · exact (div_le_iff₀ (lt_of_le_of_ne (qNorm_nonneg Q _) (Ne.symm h0))).mpr (hFL.2 u v)

/-- Nonnegativity of `Matrix.qLipschitzConst` (unconditionally for any `Q` and `F`). -/
theorem qLipschitzConst_nonneg (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) :
    0 ≤ qLipschitzConst Q F :=
  Real.sSup_nonneg fun _ hc ↦ hc.elim (fun h ↦ h ▸ le_rfl) fun ⟨_, _, _, h⟩ ↦
    h ▸ div_nonneg (qNorm_nonneg Q _) (qNorm_nonneg Q _)

/-- Upper bound criterion: any `IsQLipschitzWith Q L F` implies `qLipschitzConst Q F ≤ L`. -/
theorem qLipschitzConst_le_of_isQLipschitzWith {Q : Matrix n n ℝ} {L : ℝ}
    {F : (n → ℝ) → (n → ℝ)} (hFL : IsQLipschitzWith Q L F) : qLipschitzConst Q F ≤ L :=
  csSup_le ⟨0, Or.inl rfl⟩ fun _ hc ↦ qLipschitzSet_le hFL hc

/-- Boundedness above of the difference-quotient set defining `qLipschitzConst`. -/
theorem IsQLipschitz.bddAbove_qLipschitzSet {Q : Matrix n n ℝ} {F : (n → ℝ) → (n → ℝ)}
    (hF : IsQLipschitz Q F) :
    BddAbove
      {c : ℝ | c = 0 ∨ ∃ u v : n → ℝ, u ≠ v ∧ c = qNorm Q (F u - F v) / qNorm Q (u - v)} :=
  let ⟨L, hFL⟩ := hF; ⟨L, fun _ hc ↦ qLipschitzSet_le hFL hc⟩

/-- Pointwise Lipschitz bound $\|F(u) - F(v)\|_Q \le L_Q(F) \|u - v\|_Q$ for `Q.PosDef`. -/
theorem IsQLipschitz.qNorm_sub_le_qLipschitzConst {Q : Matrix n n ℝ} {F : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hF : IsQLipschitz Q F) (u v : n → ℝ) :
    qNorm Q (F u - F v) ≤ qLipschitzConst Q F * qNorm Q (u - v) := by
  by_cases huv : u = v
  · simp [huv]
  · exact (div_le_iff₀ (qNorm_pos hQ (sub_ne_zero.mpr huv))).mp
      (le_csSup hF.bddAbove_qLipschitzSet (Or.inr ⟨u, v, huv, rfl⟩))

/-- `qLipschitzConst Q F` is itself a valid $Q$-Lipschitz constant when `Q.PosDef`. -/
theorem IsQLipschitz.isQLipschitzWith_qLipschitzConst {Q : Matrix n n ℝ} {F : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hF : IsQLipschitz Q F) : IsQLipschitzWith Q (qLipschitzConst Q F) F :=
  ⟨qLipschitzConst_nonneg Q F, hF.qNorm_sub_le_qLipschitzConst hQ⟩

/-- Characterization of upper bounds on `qLipschitzConst Q F` for `Q.PosDef` and `0 ≤ L`. -/
theorem IsQLipschitz.qLipschitzConst_le_iff {Q : Matrix n n ℝ} {F : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hF : IsQLipschitz Q F) {L : ℝ} (hL : 0 ≤ L) :
    qLipschitzConst Q F ≤ L ↔ ∀ u v : n → ℝ, qNorm Q (F u - F v) ≤ L * qNorm Q (u - v) :=
  ⟨fun h u v ↦ (hF.qNorm_sub_le_qLipschitzConst hQ u v).trans
      (mul_le_mul_of_nonneg_right h (qNorm_nonneg Q _)),
    fun h ↦ qLipschitzConst_le_of_isQLipschitzWith ⟨hL, h⟩⟩

/-- Negating a map preserves its $Q$-Lipschitz constant. -/
theorem qLipschitzConst_neg (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) :
    qLipschitzConst Q (fun x ↦ -F x) = qLipschitzConst Q F := by
  rw [qLipschitzConst_def, qLipschitzConst_def]; congr 1; ext c
  refine or_congr_right (exists_congr fun u ↦ exists_congr fun v ↦ and_congr_right fun _ ↦ ?_)
  rw [show -F u - -F v = -(F u - F v) by abel, qNorm_neg]

/-- Every linear map `A.mulVec` is $Q$-Lipschitz when `Q.PosDef`. -/
theorem isQLipschitz_mulVec {Q : Matrix n n ℝ} (hQ : Q.PosDef) (A : Matrix n n ℝ) :
    IsQLipschitz Q A.mulVec :=
  ⟨qOpNorm Q A, qOpNorm_nonneg Q A, fun u v ↦ by
    rw [← mulVec_sub]; exact qNorm_mulVec_le_qOpNorm hQ A (u - v)⟩

/-- For any matrix `A` and `Q.PosDef`, `qLipschitzConst Q A.mulVec ≤ qOpNorm Q A`. -/
theorem qLipschitzConst_mulVec_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) (A : Matrix n n ℝ) :
    qLipschitzConst Q A.mulVec ≤ qOpNorm Q A :=
  qLipschitzConst_le_of_isQLipschitzWith
    ⟨qOpNorm_nonneg Q A, fun u v ↦ by rw [← mulVec_sub]; exact qNorm_mulVec_le_qOpNorm hQ A (u - v)⟩

/-- For any matrix `A` and `Q.PosDef`, `qLipschitzConst Q A.mulVec = qOpNorm Q A`. -/
theorem qLipschitzConst_mulVec_eq {Q : Matrix n n ℝ} (hQ : Q.PosDef) (A : Matrix n n ℝ) :
    qLipschitzConst Q A.mulVec = qOpNorm Q A :=
  le_antisymm (qLipschitzConst_mulVec_le hQ A) <|
    qOpNorm_le_of_forall_le (qLipschitzConst_nonneg Q A.mulVec) fun x ↦ by
      simpa only [mulVec_zero, sub_zero] using
        (isQLipschitz_mulVec hQ A).qNorm_sub_le_qLipschitzConst hQ x 0

private lemma isQLipschitzWith_comp {Q : Matrix n n ℝ} {LF LG : ℝ} {F G : (n → ℝ) → (n → ℝ)}
    (hG : IsQLipschitzWith Q LG G) (hF : IsQLipschitzWith Q LF F) :
    IsQLipschitzWith Q (LG * LF) (G ∘ F) :=
  ⟨mul_nonneg hG.1 hF.1, fun u v ↦ by
    simpa only [Function.comp_apply, mul_assoc] using
      (hG.2 (F u) (F v)).trans (mul_le_mul_of_nonneg_left (hF.2 u v) hG.1)⟩

/-- Composition of two $Q$-Lipschitz maps is $Q$-Lipschitz. -/
theorem IsQLipschitz.comp {Q : Matrix n n ℝ} {F G : (n → ℝ) → (n → ℝ)}
    (hG : IsQLipschitz Q G) (hF : IsQLipschitz Q F) : IsQLipschitz Q (G ∘ F) :=
  let ⟨_, hLG⟩ := hG; let ⟨_, hLF⟩ := hF; (isQLipschitzWith_comp hLG hLF).isQLipschitz

/-- Submultiplicativity under composition: $L_Q(G \circ F) \le L_Q(G)\, L_Q(F)$. -/
theorem IsQLipschitz.qLipschitzConst_comp_le {Q : Matrix n n ℝ} {F G : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hG : IsQLipschitz Q G) (hF : IsQLipschitz Q F) :
    qLipschitzConst Q (G ∘ F) ≤ qLipschitzConst Q G * qLipschitzConst Q F :=
  qLipschitzConst_le_of_isQLipschitzWith
    (isQLipschitzWith_comp (hG.isQLipschitzWith_qLipschitzConst hQ)
      (hF.isQLipschitzWith_qLipschitzConst hQ))

/-- Post-composition of a $Q$-Lipschitz map with `A.mulVec` is $Q$-Lipschitz. -/
theorem IsQLipschitz.mulVec_comp {Q : Matrix n n ℝ} (hQ : Q.PosDef) (A : Matrix n n ℝ)
    {F : (n → ℝ) → (n → ℝ)} (hF : IsQLipschitz Q F) : IsQLipschitz Q (A.mulVec ∘ F) :=
  (isQLipschitz_mulVec hQ A).comp hF

/-- Lipschitz constant bound $L_Q(A \circ F) \le \|A\|_Q\, L_Q(F)$ for `Q.PosDef`. -/
theorem IsQLipschitz.qLipschitzConst_mulVec_comp_le {Q : Matrix n n ℝ} (hQ : Q.PosDef)
    (A : Matrix n n ℝ) {F : (n → ℝ) → (n → ℝ)} (hF : IsQLipschitz Q F) :
    qLipschitzConst Q (A.mulVec ∘ F) ≤ qOpNorm Q A * qLipschitzConst Q F :=
  ((isQLipschitz_mulVec hQ A).qLipschitzConst_comp_le hQ hF).trans_eq
    (by rw [qLipschitzConst_mulVec_eq hQ A])

private lemma isQLipschitzWith_add {Q : Matrix n n ℝ} (hQ : Q.PosSemidef) {LF LG : ℝ}
    {F G : (n → ℝ) → (n → ℝ)} (hF : IsQLipschitzWith Q LF F) (hG : IsQLipschitzWith Q LG G) :
    IsQLipschitzWith Q (LF + LG) (F + G) :=
  ⟨add_nonneg hF.1 hG.1, fun u v ↦ by
    rw [show (F + G) u - (F + G) v = (F u - F v) + (G u - G v) by simp only [Pi.add_apply]; abel,
      add_mul]
    exact (qNorm_add_le hQ _ _).trans (add_le_add (hF.2 u v) (hG.2 u v))⟩

/-- Sum of two $Q$-Lipschitz maps is $Q$-Lipschitz when `Q.PosSemidef`. -/
theorem IsQLipschitz.add {Q : Matrix n n ℝ} {F G : (n → ℝ) → (n → ℝ)} (hQ : Q.PosSemidef)
    (hF : IsQLipschitz Q F) (hG : IsQLipschitz Q G) : IsQLipschitz Q (F + G) :=
  let ⟨_, hLF⟩ := hF; let ⟨_, hLG⟩ := hG; (isQLipschitzWith_add hQ hLF hLG).isQLipschitz

/-- Subadditivity of $Q$-Lipschitz constants: $L_Q(F + G) \le L_Q(F) + L_Q(G)$. -/
theorem IsQLipschitz.qLipschitzConst_add_le {Q : Matrix n n ℝ} {F G : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hF : IsQLipschitz Q F) (hG : IsQLipschitz Q G) :
    qLipschitzConst Q (F + G) ≤ qLipschitzConst Q F + qLipschitzConst Q G :=
  qLipschitzConst_le_of_isQLipschitzWith
    (isQLipschitzWith_add hQ.posSemidef (hF.isQLipschitzWith_qLipschitzConst hQ)
      (hG.isQLipschitzWith_qLipschitzConst hQ))

/-- Difference of two $Q$-Lipschitz maps is $Q$-Lipschitz when `Q.PosSemidef`. -/
theorem IsQLipschitz.sub {Q : Matrix n n ℝ} {F G : (n → ℝ) → (n → ℝ)} (hQ : Q.PosSemidef)
    (hF : IsQLipschitz Q F) (hG : IsQLipschitz Q G) : IsQLipschitz Q (F - G) := by
  obtain ⟨LF, hLF⟩ := hF; obtain ⟨LG, hLG⟩ := hG
  exact ⟨LF + LG, add_nonneg hLF.1 hLG.1, fun u v ↦ by
    rw [show (F - G) u - (F - G) v = (F u - F v) - (G u - G v) by simp only [Pi.sub_apply]; abel,
      add_mul]
    exact (qNorm_sub_le hQ _ _).trans (add_le_add (hLF.2 u v) (hLG.2 u v))⟩

/-- Scalar multiple of a $Q$-Lipschitz map is $Q$-Lipschitz. -/
theorem IsQLipschitz.smul {Q : Matrix n n ℝ} {F : (n → ℝ) → (n → ℝ)} (c : ℝ)
    (hF : IsQLipschitz Q F) : IsQLipschitz Q (fun x ↦ c • F x) := by
  obtain ⟨L, hL⟩ := hF
  exact ⟨|c| * L, mul_nonneg (abs_nonneg c) hL.1, fun u v ↦ by
    rw [← smul_sub, qNorm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hL.2 u v) (abs_nonneg c)⟩

end WeightedQLipschitz

/-! ### 2. Weighted $Q$-Logarithmic Lipschitz Constants (Söderlind 2006) -/

private lemma one_vec_ne_zero {n : Type*} [Nonempty n] :
    (fun _ : n ↦ (1 : ℝ)) ≠ (0 : n → ℝ) := fun h ↦ by
  obtain ⟨i⟩ := ‹Nonempty n›; exact (one_ne_zero (α := ℝ)) (by simpa using congr_fun h i)

section WeightedQLogLipschitz

variable {n : Type*} [Fintype n]

/-- Söderlind's (2006) weighted $Q$-logarithmic (one-sided) Lipschitz constant:
$M_Q[F] = \sup_{u \ne v} \langle u - v, F(u) - F(v) \rangle_Q / \|u - v\|_Q^2$. -/
noncomputable def qLogLipschitzConst (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) : ℝ :=
  sSup {c : ℝ | ∃ u v : n → ℝ, u ≠ v ∧ c = qInner Q (u - v) (F u - F v) / qNormSq Q (u - v)}

/-- Unfolded definition of `Matrix.qLogLipschitzConst`. -/
theorem qLogLipschitzConst_def (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) :
    qLogLipschitzConst Q F =
      sSup {c : ℝ | ∃ u v : n → ℝ, u ≠ v ∧
        c = qInner Q (u - v) (F u - F v) / qNormSq Q (u - v)} := by rfl

private lemma qLogLipschitzSet_nonempty [Nonempty n] (Q : Matrix n n ℝ) (F : (n → ℝ) → (n → ℝ)) :
    {c : ℝ | ∃ u v : n → ℝ, u ≠ v ∧
      c = qInner Q (u - v) (F u - F v) / qNormSq Q (u - v)}.Nonempty :=
  ⟨_, fun _ ↦ 1, 0, one_vec_ne_zero, rfl⟩

private lemma abs_qInner_sub_le_qLipschitzConst_mul_qNormSq {Q : Matrix n n ℝ}
    {F : (n → ℝ) → (n → ℝ)} (hQ : Q.PosDef) (hF : IsQLipschitz Q F) (u v : n → ℝ) :
    |qInner Q (u - v) (F u - F v)| ≤ qLipschitzConst Q F * qNormSq Q (u - v) :=
  calc |qInner Q (u - v) (F u - F v)|
      ≤ qNorm Q (u - v) * qNorm Q (F u - F v) := abs_qInner_le_qNorm_mul_qNorm hQ.posSemidef _ _
    _ ≤ qNorm Q (u - v) * (qLipschitzConst Q F * qNorm Q (u - v)) :=
        mul_le_mul_of_nonneg_left (hF.qNorm_sub_le_qLipschitzConst hQ u v) (qNorm_nonneg Q _)
    _ = qLipschitzConst Q F * qNormSq Q (u - v) := by rw [← qNorm_sq hQ.posSemidef]; ring

/-- Boundedness above of the one-sided Rayleigh quotients defining `qLogLipschitzConst`. -/
theorem IsQLipschitz.bddAbove_qLogLipschitzSet {Q : Matrix n n ℝ} {F : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hF : IsQLipschitz Q F) :
    BddAbove {c : ℝ | ∃ u v : n → ℝ, u ≠ v ∧
      c = qInner Q (u - v) (F u - F v) / qNormSq Q (u - v)} :=
  ⟨qLipschitzConst Q F, fun _ ⟨u, v, huv, hc⟩ ↦ hc ▸
    (div_le_iff₀ (qNormSq_pos hQ (sub_ne_zero.mpr huv))).mpr
      ((le_abs_self _).trans (abs_qInner_sub_le_qLipschitzConst_mul_qNormSq hQ hF u v))⟩

/-- One-sided Lipschitz inequality:
$\langle u - v, F(u) - F(v) \rangle_Q \le M_Q[F]\, \|u - v\|_Q^2$ for `Q.PosDef`. -/
theorem IsQLipschitz.qInner_sub_le_qLogLipschitzConst {Q : Matrix n n ℝ} {F : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hF : IsQLipschitz Q F) (u v : n → ℝ) :
    qInner Q (u - v) (F u - F v) ≤ qLogLipschitzConst Q F * qNormSq Q (u - v) := by
  by_cases huv : u = v
  · simp [huv]
  · exact (div_le_iff₀ (qNormSq_pos hQ (sub_ne_zero.mpr huv))).mp
      (le_csSup (hF.bddAbove_qLogLipschitzSet hQ) ⟨u, v, huv, rfl⟩)

/-- Upper-bound characterization on a nonempty index set:
$M_Q[F] \le \mu \iff \forall u, v,\; \langle u - v, F(u) - F(v) \rangle_Q \le \mu \|u - v\|_Q^2$. -/
theorem IsQLipschitz.qLogLipschitzConst_le_iff [Nonempty n] {Q : Matrix n n ℝ}
    {F : (n → ℝ) → (n → ℝ)} (hQ : Q.PosDef) (hF : IsQLipschitz Q F) {μ : ℝ} :
    qLogLipschitzConst Q F ≤ μ ↔
      ∀ u v : n → ℝ, qInner Q (u - v) (F u - F v) ≤ μ * qNormSq Q (u - v) :=
  ⟨fun h u v ↦ (hF.qInner_sub_le_qLogLipschitzConst hQ u v).trans
      (mul_le_mul_of_nonneg_right h (qNormSq_nonneg hQ.posSemidef _)),
    fun h ↦ csSup_le (qLogLipschitzSet_nonempty Q F) fun _ ⟨u, v, huv, hc⟩ ↦
      hc ▸ (div_le_iff₀ (qNormSq_pos hQ (sub_ne_zero.mpr huv))).mpr (h u v)⟩

/-- Lower sandwich bound $-L_Q(F) \le M_Q[F]$ for `Q.PosDef` and `[Nonempty n]`. -/
theorem IsQLipschitz.neg_qLipschitzConst_le_qLogLipschitzConst [Nonempty n] {Q : Matrix n n ℝ}
    {F : (n → ℝ) → (n → ℝ)} (hQ : Q.PosDef) (hF : IsQLipschitz Q F) :
    -qLipschitzConst Q F ≤ qLogLipschitzConst Q F := by
  let u : n → ℝ := fun _ ↦ 1
  have huv : u ≠ (0 : n → ℝ) := one_vec_ne_zero
  exact ((le_div_iff₀ (qNormSq_pos hQ (sub_ne_zero.mpr huv))).mpr <| by
    linarith [(abs_le.mp (abs_qInner_sub_le_qLipschitzConst_mul_qNormSq hQ hF u 0)).1]).trans
    (le_csSup (hF.bddAbove_qLogLipschitzSet hQ) ⟨u, 0, huv, rfl⟩)

/-- Upper sandwich bound $M_Q[F] \le L_Q(F)$ for `Q.PosDef` and `IsQLipschitz Q F`. -/
theorem IsQLipschitz.qLogLipschitzConst_le_qLipschitzConst {Q : Matrix n n ℝ}
    {F : (n → ℝ) → (n → ℝ)} (hQ : Q.PosDef) (hF : IsQLipschitz Q F) :
    qLogLipschitzConst Q F ≤ qLipschitzConst Q F := by
  by_cases hne : {c : ℝ | ∃ u v : n → ℝ, u ≠ v ∧
      c = qInner Q (u - v) (F u - F v) / qNormSq Q (u - v)}.Nonempty
  · exact csSup_le hne fun _ ⟨u, v, huv, hc⟩ ↦ hc ▸
      (div_le_iff₀ (qNormSq_pos hQ (sub_ne_zero.mpr huv))).mpr
        ((le_abs_self _).trans (abs_qInner_sub_le_qLipschitzConst_mul_qNormSq hQ hF u v))
  · rw [qLogLipschitzConst_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact qLipschitzConst_nonneg Q F

/-- Combined two-sided Lipschitz bound $|M_Q[F]| \le L_Q(F)$ for `Q.PosDef` and `[Nonempty n]`. -/
theorem IsQLipschitz.abs_qLogLipschitzConst_le [Nonempty n] {Q : Matrix n n ℝ}
    {F : (n → ℝ) → (n → ℝ)} (hQ : Q.PosDef) (hF : IsQLipschitz Q F) :
    |qLogLipschitzConst Q F| ≤ qLipschitzConst Q F :=
  abs_le.mpr ⟨hF.neg_qLipschitzConst_le_qLogLipschitzConst hQ,
    hF.qLogLipschitzConst_le_qLipschitzConst hQ⟩

/-- Subadditivity of $Q$-logarithmic Lipschitz constants: $M_Q[F + G] \le M_Q[F] + M_Q[G]$. -/
theorem qLogLipschitzConst_add_le [Nonempty n] {Q : Matrix n n ℝ} {F G : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hF : IsQLipschitz Q F) (hG : IsQLipschitz Q G) :
    qLogLipschitzConst Q (F + G) ≤ qLogLipschitzConst Q F + qLogLipschitzConst Q G :=
  ((hF.add hQ.posSemidef hG).qLogLipschitzConst_le_iff hQ).mpr fun u v ↦ by
    rw [show (F + G) u - (F + G) v = (F u - F v) + (G u - G v) by simp only [Pi.add_apply]; abel,
      qInner_add_right, add_mul]
    exact add_le_add (hF.qInner_sub_le_qLogLipschitzConst hQ u v)
      (hG.qInner_sub_le_qLogLipschitzConst hQ u v)

/-- Positive homogeneity: $M_Q[\alpha F] = \alpha\, M_Q[F]$ for $\alpha \ge 0$ and `Q.PosDef`. -/
theorem qLogLipschitzConst_smul_of_nonneg [Nonempty n] {Q : Matrix n n ℝ}
    {F : (n → ℝ) → (n → ℝ)} (hQ : Q.PosDef) (hF : IsQLipschitz Q F) {α : ℝ} (hα : 0 ≤ α) :
    qLogLipschitzConst Q (fun x ↦ α • F x) = α * qLogLipschitzConst Q F := by
  rcases eq_or_lt_of_le hα with rfl | hα_pos
  · have h0 : (fun x ↦ (0 : ℝ) • F x) = fun _ ↦ 0 := by ext x; simp
    rw [h0, zero_mul]
    exact le_antisymm
      (csSup_le (qLogLipschitzSet_nonempty Q _) fun _ ⟨_, _, _, hc⟩ ↦ by
        rw [hc, sub_self, qInner_zero_right, zero_div])
      (le_csSup (by rw [← h0]; exact (hF.smul 0).bddAbove_qLogLipschitzSet hQ)
        ⟨fun _ ↦ 1, 0, one_vec_ne_zero, by simp⟩)
  · exact le_antisymm
      (((hF.smul α).qLogLipschitzConst_le_iff hQ).mpr fun u v ↦ by
        rw [← smul_sub, qInner_smul_right, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hF.qInner_sub_le_qLogLipschitzConst hQ u v) hα_pos.le)
      ((le_div_iff₀' hα_pos).mp <| (hF.qLogLipschitzConst_le_iff hQ).mpr fun u v ↦ by
        have h := (hF.smul α).qInner_sub_le_qLogLipschitzConst hQ u v
        rw [← smul_sub, qInner_smul_right] at h
        have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hα_pos.le)
        rwa [inv_mul_cancel_left₀ hα_pos.ne', ← mul_assoc, inv_mul_eq_div] at h')

/-- Affine-shift identity: $M_Q[F + c\,\mathrm{id} + b] = M_Q[F] + c$ for `Q.PosDef`. -/
theorem qLogLipschitzConst_add_smul_id_add_const [Nonempty n] {Q : Matrix n n ℝ}
    {F : (n → ℝ) → (n → ℝ)} (hQ : Q.PosDef) (hF : IsQLipschitz Q F) (c : ℝ) (b : n → ℝ) :
    qLogLipschitzConst Q (fun x ↦ F x + c • x + b) = qLogLipschitzConst Q F + c := by
  have hsplit : ∀ u v : n → ℝ, (F u + c • u + b) - (F v + c • v + b) =
      (F u - F v) + c • (u - v) := fun u v ↦ by rw [smul_sub]; abel
  have hshift : IsQLipschitz Q (fun x ↦ F x + c • x + b) := by
    obtain ⟨L, hL⟩ := hF
    exact ⟨L + |c|, add_nonneg hL.1 (abs_nonneg c), fun u v ↦ by
      rw [hsplit u v, add_mul]
      have hadd := qNorm_add_le hQ.posSemidef (F u - F v) (c • (u - v))
      rw [qNorm_smul] at hadd; linarith [hL.2 u v]⟩
  exact le_antisymm
    ((hshift.qLogLipschitzConst_le_iff hQ).mpr fun u v ↦ by
      rw [hsplit u v, qInner_add_right, qInner_smul_right, ← qNormSq_def, add_mul]
      linarith [hF.qInner_sub_le_qLogLipschitzConst hQ u v])
    (le_sub_iff_add_le.mp <| (hF.qLogLipschitzConst_le_iff hQ).mpr fun u v ↦ by
      have h := hshift.qInner_sub_le_qLogLipschitzConst hQ u v
      rw [hsplit u v, qInner_add_right, qInner_smul_right, ← qNormSq_def] at h
      rw [sub_mul]; linarith)

/-- Lipschitz continuity in the $Q$-Lipschitz seminorm: $|M_Q[F] - M_Q[G]| \le L_Q(F - G)$. -/
theorem abs_qLogLipschitzConst_sub_le [Nonempty n] {Q : Matrix n n ℝ} {F G : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hF : IsQLipschitz Q F) (hG : IsQLipschitz Q G) :
    |qLogLipschitzConst Q F - qLogLipschitzConst Q G| ≤ qLipschitzConst Q (F - G) := by
  have h1 : qLogLipschitzConst Q F - qLogLipschitzConst Q G ≤ qLipschitzConst Q (F - G) := by
    have hadd := qLogLipschitzConst_add_le hQ hG (hF.sub hQ.posSemidef hG)
    rw [add_sub_cancel] at hadd
    linarith [(hF.sub hQ.posSemidef hG).qLogLipschitzConst_le_qLipschitzConst hQ]
  have h2 : qLogLipschitzConst Q G - qLogLipschitzConst Q F ≤ qLipschitzConst Q (F - G) := by
    have hadd := qLogLipschitzConst_add_le hQ hF (hG.sub hQ.posSemidef hF)
    rw [add_sub_cancel] at hadd
    have hsymm : qLipschitzConst Q (G - F) = qLipschitzConst Q (F - G) := by
      simpa only [show (fun x ↦ -(F - G) x) = G - F by ext x; simp [Pi.sub_apply]] using
        qLipschitzConst_neg Q (F - G)
    linarith [(hG.sub hQ.posSemidef hF).qLogLipschitzConst_le_qLipschitzConst hQ]
  exact abs_le.mpr ⟨by linarith, h1⟩

/-- Galerkin projection monotonicity: if `IsQOrthonormal Q V`, then the reduced vector field
$F_r(z) = V^{\mathsf{T}} Q F(V z)$ satisfies $M_{I_r}[F_r] \le M_Q[F]$. -/
theorem IsQOrthonormal.qLogLipschitzConst_galerkin_le {r : Type*} [Fintype r] [DecidableEq r]
    [Nonempty r] {Q : Matrix n n ℝ} {V : Matrix n r ℝ} {F : (n → ℝ) → (n → ℝ)}
    (hQ : Q.PosDef) (hV : IsQOrthonormal Q V) (hF : IsQLipschitz Q F) :
    qLogLipschitzConst (1 : Matrix r r ℝ) (fun z ↦ (Vᵀ * Q) *ᵥ F (V *ᵥ z)) ≤
      qLogLipschitzConst Q F := by
  refine csSup_le (qLogLipschitzSet_nonempty (1 : Matrix r r ℝ) _) fun _ ⟨z₁, z₂, hz, hc⟩ ↦ ?_
  rw [hc]; refine (div_le_iff₀ (qNormSq_pos PosDef.one (sub_ne_zero.mpr hz))).mpr ?_
  have hnorm : qNormSq (1 : Matrix r r ℝ) (z₁ - z₂) = qNormSq Q (V *ᵥ z₁ - V *ᵥ z₂) := by
    rw [← mulVec_sub, hV.qNormSq_mulVec, qNormSq_one]
  have hinner : qInner (1 : Matrix r r ℝ) (z₁ - z₂)
      ((Vᵀ * Q) *ᵥ F (V *ᵥ z₁) - (Vᵀ * Q) *ᵥ F (V *ᵥ z₂)) =
      qInner Q (V *ᵥ z₁ - V *ᵥ z₂) (F (V *ᵥ z₁) - F (V *ᵥ z₂)) := by
    rw [qInner_one, ← mulVec_sub, ← mulVec_sub, qInner_def, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose]
  rw [hinner, hnorm]; exact hF.qInner_sub_le_qLogLipschitzConst hQ (V *ᵥ z₁) (V *ᵥ z₂)

end WeightedQLogLipschitz

/-! ### 3. Exponential Gronwall Amplification Factors and Interval Cauchy--Schwarz -/

section GronwallFactors

/-- Integrated exponential Gronwall factor $\Phi_\alpha(t) = \int_0^t e^{\alpha \tau}\,d\tau$. -/
noncomputable def gronwallExpInt (α t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, Real.exp (α * τ)

/-- Unfolded definition of `Matrix.gronwallExpInt`. -/
theorem gronwallExpInt_def (α t : ℝ) :
    gronwallExpInt α t = ∫ τ in (0 : ℝ)..t, Real.exp (α * τ) := by rfl

@[simp, grind =] theorem gronwallExpInt_zero_left (t : ℝ) : gronwallExpInt 0 t = t := by
  simp [gronwallExpInt_def]

@[simp, grind =] theorem gronwallExpInt_zero_right (α : ℝ) : gronwallExpInt α 0 = 0 := by
  simp [gronwallExpInt_def]

/-- Closed form for `α ≠ 0`: $\Phi_\alpha(t) = (e^{\alpha t} - 1)/\alpha$. -/
theorem gronwallExpInt_eq_of_ne_zero {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    gronwallExpInt α t = (Real.exp (α * t) - 1) / α := by
  rw [gronwallExpInt_def]
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ Real.exp (α * s) / α) (Real.exp (α * τ)) τ := fun τ _ ↦ by
    have h2 : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * τ) * α) τ :=
      (by simpa using (hasDerivAt_id τ).const_mul α : HasDerivAt (fun s ↦ α * s) α τ).exp
    simpa [mul_div_cancel_right₀ _ hα] using h2.div_const α
  rw [integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t),
    mul_zero, Real.exp_zero, sub_div]

/-- Piecewise closed form of `gronwallExpInt α t` for all `α, t ∈ ℝ`. -/
theorem gronwallExpInt_eq_ite (α t : ℝ) :
    gronwallExpInt α t = if α = 0 then t else (Real.exp (α * t) - 1) / α := by
  by_cases hα : α = 0 <;> simp [hα, gronwallExpInt_eq_of_ne_zero]

/-- Nonnegativity of `gronwallExpInt α t` for `0 ≤ t`. -/
theorem gronwallExpInt_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gronwallExpInt α t :=
  integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le

/-- Convolution-form identity $\Phi_\alpha(t) = \int_0^t e^{\alpha (t - \tau)}\,d\tau$. -/
theorem gronwallExpInt_eq_integral_sub (α t : ℝ) :
    gronwallExpInt α t = ∫ τ in (0 : ℝ)..t, Real.exp (α * (t - τ)) := by
  rw [gronwallExpInt_def]
  simpa only [sub_zero, sub_self] using
    (integral_comp_sub_left (fun s ↦ Real.exp (α * s)) t (a := (0 : ℝ)) (b := t)).symm

/-- Continuity of `t ↦ gronwallExpInt α t` on `ℝ`. -/
theorem continuous_gronwallExpInt (α : ℝ) : Continuous (gronwallExpInt α) := by
  by_cases hα : α = 0
  · subst hα; rw [show gronwallExpInt 0 = id from funext gronwallExpInt_zero_left]
    exact continuous_id
  · rw [show gronwallExpInt α = fun t ↦ (Real.exp (α * t) - 1) / α from
      funext (gronwallExpInt_eq_of_ne_zero hα)]
    exact ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id : Continuous (id : ℝ → ℝ)))).sub
        continuous_const).div_const α

/-- Derivative identity $\frac{d}{dt}\Phi_\alpha(t) = e^{\alpha t}$. -/
theorem hasDerivAt_gronwallExpInt (α t : ℝ) :
    HasDerivAt (gronwallExpInt α) (Real.exp (α * t)) t := by
  have hcont : Continuous (fun τ : ℝ ↦ Real.exp (α * τ)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [show gronwallExpInt α = fun u ↦ ∫ τ in (0 : ℝ)..u, Real.exp (α * τ) from
    funext (gronwallExpInt_def α)]
  exact integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (nhds t)) hcont.continuousAt

/-- Uniform bound $\Phi_\alpha(t) \le -\alpha^{-1}$ for dissipative rate $\alpha < 0$. -/
theorem gronwallExpInt_le_neg_inv_of_neg {α : ℝ} (hα : α < 0) (t : ℝ) :
    gronwallExpInt α t ≤ -α⁻¹ := by
  rw [gronwallExpInt_eq_of_ne_zero hα.ne]
  have hnum : (1 - Real.exp (α * t)) / (-α) ≤ 1 / (-α) :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (α * t)]) (neg_pos.mpr hα).le
  have heq : (Real.exp (α * t) - 1) / α = (1 - Real.exp (α * t)) / (-α) := by
    field_simp [hα.ne]; ring
  have hinv : 1 / (-α) = -α⁻¹ := by field_simp [hα.ne]
  linarith

/-- Squared-exponential Gronwall factor $c_\alpha(t) = \int_0^t e^{2\alpha \tau}\,d\tau$. -/
noncomputable def gronwallCAlpha (α t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, Real.exp (2 * α * τ)

/-- Unfolded definition of `Matrix.gronwallCAlpha`. -/
theorem gronwallCAlpha_def (α t : ℝ) :
    gronwallCAlpha α t = ∫ τ in (0 : ℝ)..t, Real.exp (2 * α * τ) := by rfl

/-- Identification `gronwallCAlpha α t = gronwallExpInt (2 * α) t`. -/
theorem gronwallCAlpha_eq_gronwallExpInt (α t : ℝ) :
    gronwallCAlpha α t = gronwallExpInt (2 * α) t := by rfl

@[simp, grind =] theorem gronwallCAlpha_zero_left (t : ℝ) : gronwallCAlpha 0 t = t := by
  rw [gronwallCAlpha_eq_gronwallExpInt, mul_zero, gronwallExpInt_zero_left]

@[simp, grind =] theorem gronwallCAlpha_zero_right (α : ℝ) : gronwallCAlpha α 0 = 0 := by
  rw [gronwallCAlpha_eq_gronwallExpInt, gronwallExpInt_zero_right]

/-- Closed form for `α ≠ 0`: $c_\alpha(t) = (e^{2\alpha t} - 1)/(2\alpha)$. -/
theorem gronwallCAlpha_eq_of_ne_zero {α : ℝ} (hα : α ≠ 0) (t : ℝ) :
    gronwallCAlpha α t = (Real.exp (2 * α * t) - 1) / (2 * α) :=
  gronwallExpInt_eq_of_ne_zero (mul_ne_zero two_ne_zero hα) t

/-- Nonnegativity of `gronwallCAlpha α t` for `0 ≤ t`. -/
theorem gronwallCAlpha_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gronwallCAlpha α t :=
  gronwallExpInt_nonneg (2 * α) ht

/-- Continuity of `t ↦ gronwallCAlpha α t` on `ℝ`. -/
theorem continuous_gronwallCAlpha (α : ℝ) : Continuous (gronwallCAlpha α) :=
  continuous_gronwallExpInt (2 * α)

/-- Convolution-squared form $c_\alpha(t) = \int_0^t (e^{\alpha (t - \tau)})^2\,d\tau$. -/
theorem gronwallCAlpha_eq_integral_sq (α t : ℝ) :
    gronwallCAlpha α t = ∫ τ in (0 : ℝ)..t, Real.exp (α * (t - τ)) ^ 2 := by
  rw [gronwallCAlpha_eq_gronwallExpInt, gronwallExpInt_eq_integral_sub]
  exact integral_congr fun _ _ ↦ by rw [sq, ← Real.exp_add]; congr 1; ring

/-- Integrated $L^2$ Gronwall factor $C_\alpha(t) = \int_0^t c_\alpha(\tau)\,d\tau$. -/
noncomputable def gronwallCapCAlpha (α t : ℝ) : ℝ := ∫ τ in (0 : ℝ)..t, gronwallCAlpha α τ

/-- Unfolded definition of `Matrix.gronwallCapCAlpha`. -/
theorem gronwallCapCAlpha_def (α t : ℝ) :
    gronwallCapCAlpha α t = ∫ τ in (0 : ℝ)..t, gronwallCAlpha α τ := by rfl

@[simp, grind =] theorem gronwallCapCAlpha_zero_right (α : ℝ) : gronwallCapCAlpha α 0 = 0 := by
  simp [gronwallCapCAlpha_def]

/-- Nonnegativity of `gronwallCapCAlpha α t` for `0 ≤ t`. -/
theorem gronwallCapCAlpha_nonneg (α : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gronwallCapCAlpha α t :=
  integral_nonneg ht fun _ hτ ↦ gronwallCAlpha_nonneg α hτ.1

/-- Evaluation at $\alpha = 0$: $C_0(t) = t^2 / 2$. -/
@[simp, grind =] theorem gronwallCapCAlpha_zero_left (t : ℝ) :
    gronwallCapCAlpha 0 t = t ^ 2 / 2 := by
  rw [gronwallCapCAlpha_def]; simp only [gronwallCAlpha_zero_left]
  have hderiv : ∀ τ ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) τ τ := fun τ _ ↦ by
    simpa using ((hasDerivAt_pow 2 τ).div_const (2 : ℝ))
  rw [integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 t)]; norm_num

/-- **Interval-integral Cauchy--Schwarz inequality** for functions continuous on `[a, b]`
(`a ≤ b`): $\int_a^b f(\tau) g(\tau)\,d\tau \le \sqrt{\int_a^b f(\tau)^2\,d\tau}\,
\sqrt{\int_a^b g(\tau)^2\,d\tau}$. -/
theorem intervalIntegral_mul_le_sqrt_mul_sqrt {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b)) :
    ∫ τ in a..b, f τ * g τ ≤
      Real.sqrt (∫ τ in a..b, f τ ^ 2) * Real.sqrt (∫ τ in a..b, g τ ^ 2) := by
  have hf2 : IntervalIntegrable (fun τ ↦ f τ ^ 2) volume a b :=
    (hf.pow 2).intervalIntegrable_of_Icc hab
  have hg2 : IntervalIntegrable (fun τ ↦ g τ ^ 2) volume a b :=
    (hg.pow 2).intervalIntegrable_of_Icc hab
  have hfg : IntervalIntegrable (fun τ ↦ f τ * g τ) volume a b :=
    (hf.mul hg).intervalIntegrable_of_Icc hab
  set Iff : ℝ := ∫ τ in a..b, f τ ^ 2; set Igg : ℝ := ∫ τ in a..b, g τ ^ 2
  set Ifg : ℝ := ∫ τ in a..b, f τ * g τ
  have hIff : 0 ≤ Iff := integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hIgg : 0 ≤ Igg := integral_nonneg hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ s : ℝ, 0 ≤ Iff - 2 * s * Ifg + s ^ 2 * Igg := fun s ↦ by
    have h0 : 0 ≤ ∫ τ in a..b, (f τ - s * g τ) ^ 2 := integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [show (fun τ ↦ (f τ - s * g τ) ^ 2) =
        fun τ ↦ f τ ^ 2 - (2 * s) * (f τ * g τ) + s ^ 2 * g τ ^ 2 by ext τ; ring,
      integral_add (hf2.sub (hfg.const_mul (2 * s))) (hg2.const_mul (s ^ 2)),
      integral_sub hf2 (hfg.const_mul (2 * s)), integral_const_mul, integral_const_mul] at h0
    linarith
  have hdisc : Ifg ^ 2 ≤ Iff * Igg := by
    by_cases h0 : Igg = 0
    · have hIfg0 : Ifg = 0 := by_contra fun hne ↦ by
        have hlt := hquad ((Iff + 1) / (2 * Ifg)); rw [h0, mul_zero, add_zero] at hlt
        have hmul : 2 * ((Iff + 1) / (2 * Ifg)) * Ifg = Iff + 1 := by field_simp [hne]
        linarith
      rw [hIfg0, h0]; norm_num
    · have hIgg_pos : 0 < Igg := lt_of_le_of_ne hIgg (Ne.symm h0)
      have hmul := mul_le_mul_of_nonneg_left (hquad (Ifg / Igg)) hIgg_pos.le
      have hsimp : Igg * (Iff - 2 * (Ifg / Igg) * Ifg + (Ifg / Igg) ^ 2 * Igg) =
          Iff * Igg - Ifg ^ 2 := by field_simp [hIgg_pos.ne']; ring
      linarith
  calc Ifg ≤ |Ifg| := le_abs_self Ifg
    _ = Real.sqrt (Ifg ^ 2) := (Real.sqrt_sq_eq_abs Ifg).symm
    _ ≤ Real.sqrt (Iff * Igg) := Real.sqrt_le_sqrt hdisc
    _ = Real.sqrt Iff * Real.sqrt Igg := Real.sqrt_mul hIff Igg

end GronwallFactors

/-! ### 4. Regularized Differential Norm Gronwall Inequalities -/

section RegularizedGronwall

private lemma hasDerivAt_sqrt_qNormSq_add_sq {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) {e : ℝ → n → ℝ} {v : n → ℝ} {τ : ℝ} (he : HasDerivAt e v τ)
    {ε : ℝ} (hε : 0 < ε) :
    HasDerivAt (fun s ↦ Real.sqrt (qNormSq Q (e s) + ε ^ 2))
      (qInner Q (e τ) v / Real.sqrt (qNormSq Q (e τ) + ε ^ 2)) τ := by
  have hQsymm : Qᵀ = Q := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hQ.1
  have hsq : HasDerivAt (fun s ↦ qNormSq Q (e s) + ε ^ 2) (2 * qInner Q (e τ) v) τ := by
    have hmul := ((Dynamics.hasDerivAt_comp_of_hasFDerivAt_dotProductCLM he
      (Dynamics.hasFDerivAt_quadraticForm hQsymm (e τ))).const_mul (2 : ℝ)).add_const (ε ^ 2)
    have hfun : (fun s ↦ 2 * ((1 / 2 : ℝ) * (e s ⬝ᵥ Q *ᵥ e s)) + ε ^ 2) =
        fun s ↦ qNormSq Q (e s) + ε ^ 2 := by ext s; rw [qNormSq_def, qInner_def]; ring
    have hder : 2 * ((Q *ᵥ e τ) ⬝ᵥ v) = 2 * qInner Q (e τ) v := by
      rw [qInner_def, dotProduct_mulVec, ← mulVec_transpose, hQsymm]
    rwa [hfun, hder] at hmul
  have hpos : 0 < qNormSq Q (e τ) + ε ^ 2 :=
    add_pos_of_nonneg_of_pos (qNormSq_nonneg hQ (e τ)) (sq_pos_of_pos hε)
  have hsqrt := hsq.sqrt hpos.ne'; rwa [mul_div_mul_left _ _ two_ne_zero] at hsqrt

/-- **Regularized differential weighted-norm Gronwall inequality**: if `Q.PosSemidef`, `t₀ ≤ t`,
`e` is differentiable on `[t₀, t]` with derivative `e'`, `b` is continuous and nonnegative on
`[t₀, t]`, and $\langle e(\tau), e'(\tau) \rangle_Q \le \alpha \|e(\tau)\|_Q^2 + \|e(\tau)\|_Q
b(\tau)$ on $[t_0, t]$, then
$$\|e(t)\|_Q \le e^{\alpha (t - t_0)} \|e(t_0)\|_Q + \int_{t_0}^t e^{\alpha (t - \tau)}
b(\tau)\,d\tau.$$ -/
theorem qNorm_le_gronwall_of_qInner_deriv_le {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosSemidef) {e e' : ℝ → n → ℝ} {b : ℝ → ℝ} {α t₀ t : ℝ} (ht : t₀ ≤ t)
    (he : ∀ τ ∈ Set.Icc t₀ t, HasDerivAt e (e' τ) τ) (hb : ContinuousOn b (Set.Icc t₀ t))
    (hb_nn : ∀ τ ∈ Set.Icc t₀ t, 0 ≤ b τ)
    (hdiff : ∀ τ ∈ Set.Icc t₀ t,
      qInner Q (e τ) (e' τ) ≤ α * qNormSq Q (e τ) + qNorm Q (e τ) * b τ) :
    qNorm Q (e t) ≤
      Real.exp (α * (t - t₀)) * qNorm Q (e t₀) +
        ∫ τ in t₀..t, Real.exp (α * (t - τ)) * b τ := by
  have he_c : ContinuousOn e (Set.Icc t₀ t) := fun τ hτ ↦ (he τ hτ).continuousAt.continuousWithinAt
  have hqsq_c : ContinuousOn (fun τ ↦ qNormSq Q (e τ)) (Set.Icc t₀ t) := by
    have hQe : ContinuousOn (fun τ ↦ Q *ᵥ e τ) (Set.Icc t₀ t) := by
      simpa only [Function.comp_def, Dynamics.mulVecCLM_apply] using
        (Dynamics.mulVecCLM Q).continuous.comp_continuousOn he_c
    simpa only [qNormSq_def, qInner_def] using Dynamics.continuousOn_dotProduct he_c hQe
  set μ_neg : ℝ := max (-α) 0
  have hμ_nn : 0 ≤ μ_neg := le_max_right (-α) 0; have hμ_ge : -α ≤ μ_neg := le_max_left (-α) 0
  have hexp_c : Continuous (fun s : ℝ ↦ Real.exp (-α * s)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hexp_b_int : IntervalIntegrable (fun s ↦ Real.exp (-α * s) * b s) volume t₀ t :=
    (hexp_c.continuousOn.mul hb).intervalIntegrable_of_Icc ht
  have hreg : ∀ ε : ℝ, 0 < ε → qNorm Q (e t) ≤ Real.exp (α * (t - t₀)) * qNorm Q (e t₀) +
      (∫ s in t₀..t, Real.exp (α * (t - s)) * b s) +
      ε * (Real.exp (α * (t - t₀)) + μ_neg * ∫ s in t₀..t, Real.exp (α * (t - s))) := fun ε hε ↦ by
    let φ : ℝ → ℝ := fun τ ↦ Real.sqrt (qNormSq Q (e τ) + ε ^ 2)
    let h : ℝ → ℝ := fun s ↦ Real.exp (-α * s) * (b s + μ_neg * ε)
    let g : ℝ → ℝ := fun τ ↦ Real.exp (-α * τ) * φ τ - ∫ s in t₀..τ, h s
    have hh_c : ContinuousOn h (Set.Icc t₀ t) := hexp_c.continuousOn.mul (hb.add continuousOn_const)
    have hh_int := hh_c.intervalIntegrable_of_Icc (μ := volume) ht
    have hh_on : MeasureTheory.IntegrableOn h (Set.uIcc t₀ t) volume := by
      rw [Set.uIcc_of_le ht]; exact hh_c.integrableOn_Icc
    have hg_c : ContinuousOn g (Set.Icc t₀ t) :=
      (hexp_c.continuousOn.mul (hqsq_c.add continuousOn_const).sqrt).sub
        ((continuousOn_primitive_interval hh_on).mono Set.Icc_subset_uIcc)
    have hg_d : ∀ τ ∈ interior (Set.Icc t₀ t), HasDerivAt g
        (Real.exp (-α * τ) * (qInner Q (e τ) (e' τ) / φ τ - α * φ τ - (b τ + μ_neg * ε))) τ := by
      intro τ hτ; rw [interior_Icc] at hτ
      have hτ_icc : τ ∈ Set.Icc t₀ t := Set.Ioo_subset_Icc_self hτ
      have hint_d : HasDerivAt (fun u ↦ ∫ s in t₀..u, h s) (h τ) τ :=
        integral_hasDerivAt_right
          (hh_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc hτ_icc)))
          ((hh_c.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ)
          (hh_c.continuousAt (Icc_mem_nhds hτ.1 hτ.2))
      have hexp_d : HasDerivAt (fun u ↦ Real.exp (-α * u)) (Real.exp (-α * τ) * (-α)) τ :=
        (by simpa using (hasDerivAt_id τ).const_mul (-α) : HasDerivAt (fun u ↦ -α * u) (-α) τ).exp
      have hprod := (hexp_d.mul (hasDerivAt_sqrt_qNormSq_add_sq hQ (he τ hτ_icc) hε)).sub hint_d
      convert hprod using 1; dsimp only [h]; ring
    have hg_np : ∀ τ ∈ interior (Set.Icc t₀ t), deriv g τ ≤ 0 := fun τ hτ ↦ by
      rw [(hg_d τ hτ).deriv]; rw [interior_Icc] at hτ
      have hτ_icc : τ ∈ Set.Icc t₀ t := Set.Ioo_subset_Icc_self hτ
      have hε_le : ε ≤ φ τ := by
        rw [← Real.sqrt_sq hε.le]; exact Real.sqrt_le_sqrt (by linarith [qNormSq_nonneg hQ (e τ)])
      have hφ_pos : 0 < φ τ := lt_of_lt_of_le hε hε_le
      have hq_le : qNorm Q (e τ) ≤ φ τ := by
        rw [qNorm_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
      have hφ_sq : φ τ ^ 2 = qNormSq Q (e τ) + ε ^ 2 :=
        Real.sq_sqrt (add_nonneg (qNormSq_nonneg hQ (e τ)) (sq_nonneg ε))
      have hnum : qInner Q (e τ) (e' τ) - α * φ τ ^ 2 - (b τ + μ_neg * ε) * φ τ ≤ 0 := by
        have hd := hdiff τ hτ_icc
        have h1 : 0 ≤ (φ τ - qNorm Q (e τ)) * b τ := mul_nonneg (by linarith) (hb_nn τ hτ_icc)
        have h2 : 0 ≤ (α * ε + μ_neg * φ τ) * ε := mul_nonneg (by nlinarith) hε.le
        nlinarith
      have heq : (qInner Q (e τ) (e' τ) / φ τ - α * φ τ - (b τ + μ_neg * ε)) * φ τ =
          qInner Q (e τ) (e' τ) - α * φ τ ^ 2 - (b τ + μ_neg * ε) * φ τ := by
        field_simp [hφ_pos.ne']
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by nlinarith)
    have hgt : g t ≤ Real.exp (-α * t₀) * φ t₀ := by
      simpa only [g, integral_same, sub_zero] using
        antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hg_c
          (fun τ hτ ↦ (hg_d τ hτ).differentiableAt.differentiableWithinAt) hg_np
          (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have hmul_exp : φ t ≤ Real.exp (α * (t - t₀)) * φ t₀ +
        Real.exp (α * t) * ∫ s in t₀..t, h s := by
      have h1 := mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp hgt) (Real.exp_pos (α * t)).le
      rw [mul_add, ← mul_assoc, ← Real.exp_add, show α * t + -α * t = 0 by ring, Real.exp_zero,
        one_mul, ← mul_assoc, ← Real.exp_add, show α * t + -α * t₀ = α * (t - t₀) by ring] at h1
      exact h1
    have hφt_ge : qNorm Q (e t) ≤ φ t := by
      rw [qNorm_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])
    have hφt₀_le : φ t₀ ≤ qNorm Q (e t₀) + ε :=
      Real.sqrt_le_iff.mpr ⟨add_nonneg (qNorm_nonneg Q _) hε.le, by
        rw [add_sq, qNorm_sq hQ]; nlinarith [qNorm_nonneg Q (e t₀)]⟩
    have hint_split : Real.exp (α * t) * ∫ s in t₀..t, h s =
        (∫ s in t₀..t, Real.exp (α * (t - s)) * b s) +
          ε * (μ_neg * ∫ s in t₀..t, Real.exp (α * (t - s))) := by
      rw [show h = fun s ↦ Real.exp (-α * s) * b s + (μ_neg * ε) * Real.exp (-α * s) by
          ext s; dsimp only [h]; ring,
        integral_add hexp_b_int ((hexp_c.intervalIntegrable t₀ t).const_mul (μ_neg * ε)),
        integral_const_mul, mul_add, ← integral_const_mul]
      have h1 : (∫ s in t₀..t, Real.exp (α * t) * (Real.exp (-α * s) * b s)) =
          ∫ s in t₀..t, Real.exp (α * (t - s)) * b s :=
        integral_congr fun s _ ↦ by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
      have h3 : Real.exp (α * t) * ∫ s in t₀..t, Real.exp (-α * s) =
          ∫ s in t₀..t, Real.exp (α * (t - s)) := by
        rw [← integral_const_mul]
        exact integral_congr fun s _ ↦ by rw [← Real.exp_add]; congr 1; ring
      rw [h1, show Real.exp (α * t) * (μ_neg * ε * ∫ s in t₀..t, Real.exp (-α * s)) =
          ε * (μ_neg * (Real.exp (α * t) * ∫ s in t₀..t, Real.exp (-α * s))) by ring, h3]
    rw [hint_split] at hmul_exp
    linarith [mul_le_mul_of_nonneg_left hφt₀_le (Real.exp_pos (α * (t - t₀))).le]
  set C : ℝ := Real.exp (α * (t - t₀)) + μ_neg * ∫ s in t₀..t, Real.exp (α * (t - s))
  have hC_pos : 0 < C := add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (mul_nonneg hμ_nn (integral_nonneg ht fun _ _ ↦ (Real.exp_pos _).le))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have h := hreg (δ / C) (div_pos hδ hC_pos); rwa [div_mul_cancel₀ δ hC_pos.ne'] at h

/-- **Regularized differential Euclidean-norm Gronwall inequality** on `[0, t]`:
if `0 ≤ t`, `e` is differentiable on `[0, t]` with derivative `e'`, `b` is continuous and
nonnegative on `[0, t]`, and $e(\tau)^{\mathsf{T}} e'(\tau) \le \alpha \|e(\tau)\|_2^2 +
\|e(\tau)\|_2 b(\tau)$ on $[0, t]$, then
$$\|e(t)\|_2 \le e^{\alpha t} \|e(0)\|_2 + \int_0^t e^{\alpha (t - \tau)} b(\tau)\,d\tau.$$ -/
theorem qNorm_one_le_gronwall_of_dotProduct_deriv_le {r : Type*} [Fintype r] [DecidableEq r]
    {e e' : ℝ → r → ℝ} {b : ℝ → ℝ} {α t : ℝ} (ht : 0 ≤ t)
    (he : ∀ τ ∈ Set.Icc 0 t, HasDerivAt e (e' τ) τ) (hb : ContinuousOn b (Set.Icc 0 t))
    (hb_nn : ∀ τ ∈ Set.Icc 0 t, 0 ≤ b τ)
    (hdiff : ∀ τ ∈ Set.Icc 0 t,
      dotProduct (e τ) (e' τ) ≤ α * qNormSq (1 : Matrix r r ℝ) (e τ) +
        qNorm (1 : Matrix r r ℝ) (e τ) * b τ) :
    qNorm (1 : Matrix r r ℝ) (e t) ≤
      Real.exp (α * t) * qNorm (1 : Matrix r r ℝ) (e 0) +
        ∫ τ in (0 : ℝ)..t, Real.exp (α * (t - τ)) * b τ := by
  simpa only [sub_zero] using
    qNorm_le_gronwall_of_qInner_deriv_le (PosDef.one (n := r) (R := ℝ)).posSemidef ht he hb hb_nn
      (fun τ hτ ↦ by simpa only [qInner_one] using hdiff τ hτ)

/-- Constant-forcing zero-initial-error corollary: if `e 0 = 0` and
$e(\tau)^{\mathsf{T}} e'(\tau) \le \alpha \|e(\tau)\|_2^2 + \|e(\tau)\|_2 c$ ($c \ge 0$), then
$\|e(t)\|_2 \le c\,\Phi_\alpha(t)$. -/
theorem qNorm_one_le_mul_gronwallExpInt_of_dotProduct_deriv_le {r : Type*} [Fintype r]
    [DecidableEq r] {e e' : ℝ → r → ℝ} {α c t : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (he0 : e 0 = 0)
    (he : ∀ τ ∈ Set.Icc 0 t, HasDerivAt e (e' τ) τ)
    (hdiff : ∀ τ ∈ Set.Icc 0 t,
      dotProduct (e τ) (e' τ) ≤ α * qNormSq (1 : Matrix r r ℝ) (e τ) +
        qNorm (1 : Matrix r r ℝ) (e τ) * c) :
    qNorm (1 : Matrix r r ℝ) (e t) ≤ c * gronwallExpInt α t := by
  have h := qNorm_one_le_gronwall_of_dotProduct_deriv_le ht he continuousOn_const
    (fun _ _ ↦ hc) hdiff
  rw [he0, qNorm_zero, mul_zero, zero_add, integral_mul_const, mul_comm] at h
  rwa [gronwallExpInt_eq_integral_sub]

/-- **$L^2$-squared integral Gronwall bound** on `[0, T]`: under the differential inequality
$e(\tau)^{\mathsf{T}} e'(\tau) \le \alpha \|e(\tau)\|_2^2 + \|e(\tau)\|_2 b(\tau)$ on $[0, T]$,
$$\int_0^T \|e(t)\|_2^2\,dt \le 2 c_\alpha(T) \|e(0)\|_2^2 +
2 C_\alpha(T) \int_0^T b(t)^2\,dt.$$ -/
theorem integral_qNormSq_one_le_of_dotProduct_deriv_le {r : Type*} [Fintype r] [DecidableEq r]
    {e e' : ℝ → r → ℝ} {b : ℝ → ℝ} {α T : ℝ} (hT : 0 ≤ T)
    (he : ∀ τ ∈ Set.Icc 0 T, HasDerivAt e (e' τ) τ) (hb : ContinuousOn b (Set.Icc 0 T))
    (hb_nn : ∀ τ ∈ Set.Icc 0 T, 0 ≤ b τ)
    (hdiff : ∀ τ ∈ Set.Icc 0 T,
      dotProduct (e τ) (e' τ) ≤ α * qNormSq (1 : Matrix r r ℝ) (e τ) +
        qNorm (1 : Matrix r r ℝ) (e τ) * b τ) :
    ∫ t in (0 : ℝ)..T, qNormSq (1 : Matrix r r ℝ) (e t) ≤
      2 * gronwallCAlpha α T * qNormSq (1 : Matrix r r ℝ) (e 0) +
        2 * gronwallCapCAlpha α T * ∫ t in (0 : ℝ)..T, b t ^ 2 := by
  have h1psd : (1 : Matrix r r ℝ).PosSemidef := (PosDef.one (n := r) (R := ℝ)).posSemidef
  have he_c : ContinuousOn e (Set.Icc 0 T) := fun τ hτ ↦ (he τ hτ).continuousAt.continuousWithinAt
  have hqsq_c : ContinuousOn (fun t ↦ qNormSq (1 : Matrix r r ℝ) (e t)) (Set.Icc 0 T) := by
    simpa only [qNormSq_one] using Dynamics.continuousOn_dotProduct he_c he_c
  have hb2_int : IntervalIntegrable (fun τ ↦ b τ ^ 2) volume 0 T :=
    (hb.pow 2).intervalIntegrable_of_Icc hT
  have hpt : ∀ t ∈ Set.Icc 0 T, qNormSq (1 : Matrix r r ℝ) (e t) ≤
      (2 * qNormSq (1 : Matrix r r ℝ) (e 0)) * Real.exp (2 * α * t) +
        (2 * ∫ τ in (0 : ℝ)..T, b τ ^ 2) * gronwallCAlpha α t := fun t ht ↦ by
    have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
    have hgron := qNorm_one_le_gronwall_of_dotProduct_deriv_le ht.1
      (fun τ hτ ↦ he τ (hsub hτ)) (hb.mono hsub) (fun τ hτ ↦ hb_nn τ (hsub hτ))
      (fun τ hτ ↦ hdiff τ (hsub hτ))
    set A : ℝ := Real.exp (α * t) * qNorm (1 : Matrix r r ℝ) (e 0)
    set B : ℝ := ∫ τ in (0 : ℝ)..t, Real.exp (α * (t - τ)) * b τ
    have hA_nn : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (qNorm_nonneg _ _)
    have hB_nn : 0 ≤ B :=
      integral_nonneg ht.1 fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le (hb_nn τ (hsub hτ))
    have hsq : qNormSq (1 : Matrix r r ℝ) (e t) ≤ 2 * A ^ 2 + 2 * B ^ 2 := by
      have h1 := (sq_le_sq₀ (qNorm_nonneg _ _) (add_nonneg hA_nn hB_nn)).mpr hgron
      rw [qNorm_sq h1psd] at h1; nlinarith [sq_nonneg (A - B)]
    have hA_sq : A ^ 2 = qNormSq (1 : Matrix r r ℝ) (e 0) * Real.exp (2 * α * t) := by
      dsimp only [A]; rw [mul_pow, qNorm_sq h1psd, sq, ← Real.exp_add, mul_comm]; congr 2; ring
    have hB_sq : B ^ 2 ≤ gronwallCAlpha α t * ∫ τ in (0 : ℝ)..T, b τ ^ 2 := by
      have hexp_c : ContinuousOn (fun τ ↦ Real.exp (α * (t - τ))) (Set.Icc 0 t) :=
        (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn
      have hcs := (sq_le_sq₀ hB_nn (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mpr
        (intervalIntegral_mul_le_sqrt_mul_sqrt ht.1 hexp_c (hb.mono hsub))
      rw [mul_pow, Real.sq_sqrt (integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _),
        ← gronwallCAlpha_eq_integral_sq] at hcs
      have hmono : ∫ τ in (0 : ℝ)..t, b τ ^ 2 ≤ ∫ τ in (0 : ℝ)..T, b τ ^ 2 := by
        have hadd := integral_add_adjacent_intervals
          (hb2_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.Icc_subset_uIcc ht)))
          (hb2_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc ht) Set.right_mem_uIcc))
        have htail : 0 ≤ ∫ τ in t..T, b τ ^ 2 := integral_nonneg ht.2 fun _ _ ↦ sq_nonneg _
        linarith
      exact hcs.trans (mul_le_mul_of_nonneg_left hmono (gronwallCAlpha_nonneg α ht.1))
    nlinarith
  have hint_r1 : IntervalIntegrable
      (fun t ↦ (2 * qNormSq (1 : Matrix r r ℝ) (e 0)) * Real.exp (2 * α * t)) volume 0 T :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable
      0 T).const_mul _
  have hint_r2 : IntervalIntegrable
      (fun t ↦ (2 * ∫ τ in (0 : ℝ)..T, b τ ^ 2) * gronwallCAlpha α t) volume 0 T :=
    ((continuous_gronwallCAlpha α).intervalIntegrable 0 T).const_mul _
  have hint := integral_mono_on hT (hqsq_c.intervalIntegrable_of_Icc hT) (hint_r1.add hint_r2) hpt
  rw [integral_add hint_r1 hint_r2, integral_const_mul, integral_const_mul,
    ← gronwallCAlpha_def, ← gronwallCapCAlpha_def] at hint
  linarith

/-- **Perturbed ODE trajectory stability bound**: if $M_Q[f(\tau, \cdot)] \le \alpha$ for all
$\tau \in [t_0, t]$ and $x'(\tau) = f(\tau, x(\tau))$,
$\hat{x}'(\tau) = f(\tau, \hat{x}(\tau)) + d(\tau)$ with $t \mapsto \|d(t)\|_Q$ continuous on
$[t_0, t]$, then
$$\|x(t) - \hat{x}(t)\|_Q \le e^{\alpha (t - t_0)} \|x(t_0) - \hat{x}(t_0)\|_Q +
\int_{t_0}^t e^{\alpha (t - \tau)} \|d(\tau)\|_Q\,d\tau.$$ -/
theorem qNorm_sub_le_gronwall_of_qLogLipschitzConst {n : Type*} [Fintype n] {Q : Matrix n n ℝ}
    (hQ : Q.PosDef) {f : ℝ → (n → ℝ) → (n → ℝ)} {x xhat d : ℝ → n → ℝ} {α t₀ t : ℝ}
    (ht : t₀ ≤ t)
    (hf : ∀ τ ∈ Set.Icc t₀ t, IsQLipschitz Q (f τ) ∧ qLogLipschitzConst Q (f τ) ≤ α)
    (hx : ∀ τ ∈ Set.Icc t₀ t, HasDerivAt x (f τ (x τ)) τ)
    (hxhat : ∀ τ ∈ Set.Icc t₀ t, HasDerivAt xhat (f τ (xhat τ) + d τ) τ)
    (hd : ContinuousOn (fun τ ↦ qNorm Q (d τ)) (Set.Icc t₀ t)) :
    qNorm Q (x t - xhat t) ≤
      Real.exp (α * (t - t₀)) * qNorm Q (x t₀ - xhat t₀) +
        ∫ τ in t₀..t, Real.exp (α * (t - τ)) * qNorm Q (d τ) := by
  refine qNorm_le_gronwall_of_qInner_deriv_le hQ.posSemidef ht
    (fun τ hτ ↦ (hx τ hτ).sub (hxhat τ hτ)) hd (fun τ _ ↦ qNorm_nonneg Q (d τ)) fun τ hτ ↦ ?_
  dsimp only [Pi.sub_apply]
  rw [show f τ (x τ) - (f τ (xhat τ) + d τ) = (f τ (x τ) - f τ (xhat τ)) - d τ by abel,
    qInner_sub_right]
  have h1 := ((hf τ hτ).1.qInner_sub_le_qLogLipschitzConst hQ (x τ) (xhat τ)).trans
    (mul_le_mul_of_nonneg_right (hf τ hτ).2 (qNormSq_nonneg hQ.posSemidef _))
  have h2 := (neg_le_abs (qInner Q (x τ - xhat τ) (d τ))).trans
    (abs_qInner_le_qNorm_mul_qNorm hQ.posSemidef _ _)
  linarith

end RegularizedGronwall

/-! ### 5. Non-Vacuity and Sharpness Witnesses on `Fin 2` -/

section Witnesses

private lemma diag_one_four_posDef_ll : (Matrix.diagonal (![1, 4] : Fin 2 → ℝ)).PosDef :=
  PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num

private lemma diag_one_four_ne_one_ll : (Matrix.diagonal (![1, 4] : Fin 2 → ℝ)) ≠ 1 := fun h ↦ by
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h; simp at h11

/-- **Sharpness witness separating `qLogLipschitzConst` from `qLipschitzConst` on `Fin 2`**:
for $Q = \mathrm{diag}(1, 4)$ and $F(x) = -2 x$, $L_Q(F) = 2 > 0$ while $M_Q[F] = -2 < 0$. -/
theorem qLogLipschitzConst_neg_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ (-2 : ℝ) • x
    Q ≠ 1 ∧ Q.PosDef ∧ IsQLipschitz Q F ∧ qLipschitzConst Q F = 2 ∧
      qLogLipschitzConst Q F = -2 ∧ qLogLipschitzConst Q F < 0 ∧ 0 < qLipschitzConst Q F := by
  dsimp only
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let F : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ (-2 : ℝ) • x
  have hQ : Q.PosDef := diag_one_four_posDef_ll
  have hFL : IsQLipschitzWith Q 2 F :=
    ⟨by norm_num, fun u v ↦ by dsimp only [F]; rw [← smul_sub, qNorm_smul]; norm_num⟩
  have hF : IsQLipschitz Q F := hFL.isQLipschitz
  let u : Fin 2 → ℝ := ![1, 0]
  have hu : u ≠ 0 := fun h ↦ (one_ne_zero (α := ℝ)) (by simpa [u] using congr_fun h 0)
  have hL : qLipschitzConst Q F = 2 := le_antisymm (qLipschitzConst_le_of_isQLipschitzWith hFL) <|
    by
      have hpos : 0 < qNorm Q u := qNorm_pos hQ hu
      have hle := hF.qNorm_sub_le_qLipschitzConst hQ u 0
      rw [show F u - F 0 = (-2 : ℝ) • u by simp [F], sub_zero, qNorm_smul,
        show |(-2 : ℝ)| = 2 by norm_num] at hle; nlinarith
  have hM : qLogLipschitzConst Q F = -2 := le_antisymm
    ((hF.qLogLipschitzConst_le_iff hQ).mpr fun u v ↦ by
      dsimp only [F]; rw [← smul_sub, qInner_smul_right, ← qNormSq_def]) <| by
    have hpos : 0 < qNormSq Q u := qNormSq_pos hQ hu
    have hle := hF.qInner_sub_le_qLogLipschitzConst hQ u 0
    rw [show F u - F 0 = (-2 : ℝ) • u by simp [F], sub_zero, qInner_smul_right,
      ← qNormSq_def] at hle; nlinarith
  exact ⟨diag_one_four_ne_one_ll, hQ, hF, hL, hM, by linarith, by linarith⟩

/-- **Negative non-vacuity witness for `Matrix.IsQLipschitz` on `Fin 2`**: the quadratic map
$G(x) = (x_0^2, 0)$ is not $Q$-Lipschitz for $Q = \mathrm{diag}(1, 4)$. -/
theorem not_isQLipschitz_witness_fin_two :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
    let G : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun x ↦ ![x 0 ^ 2, 0]
    ¬ IsQLipschitz Q G := by
  dsimp only; rintro ⟨L, hL0, hL⟩
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  have hbound := hL ![L + 1, 0] 0
  have hq : ∀ c : ℝ, 0 ≤ c → qNorm Q ![c, 0] = c := fun c hc ↦ by
    rw [qNorm_def, qNormSq_def, qInner_def, show dotProduct ![c, 0] (Q *ᵥ ![c, 0]) = c ^ 2 by
      simp [Q, dotProduct, mulVec_diagonal, Fin.sum_univ_two]; ring, Real.sqrt_sq hc]
  dsimp only at hbound
  rw [sub_zero, hq (L + 1) (by linarith), show (![L + 1, 0] 0 ^ 2 : ℝ) = (L + 1) ^ 2 by simp,
    show (![(0 : Fin 2 → ℝ) 0 ^ 2, 0] : Fin 2 → ℝ) = 0 by ext i; fin_cases i <;> simp,
    sub_zero, hq ((L + 1) ^ 2) (sq_nonneg _)] at hbound
  nlinarith

/-- **Equality sharpness witness for `qNorm_one_le_gronwall_of_dotProduct_deriv_le` on `Fin 2`**:
with dissipative rate $\alpha = -1$, positive forcing $b(\tau) = e^{-\tau}$, and trajectory
$e(\tau) = ((1 + \tau) e^{-\tau}, 0)$, both the one-sided differential inequality and the
Gronwall integral bound attain exact equality for every $t \ge 0$. -/
theorem gronwall_ode_sharpness_witness_fin_two (t : ℝ) (ht : 0 ≤ t) :
    let e : ℝ → Fin 2 → ℝ := fun τ ↦ ![(1 + τ) * Real.exp (-τ), 0]
    let e' : ℝ → Fin 2 → ℝ := fun τ ↦ ![-τ * Real.exp (-τ), 0]
    let b : ℝ → ℝ := fun τ ↦ Real.exp (-τ)
    (∀ τ ∈ Set.Icc 0 t, HasDerivAt e (e' τ) τ) ∧
      (∀ τ ∈ Set.Icc 0 t,
        dotProduct (e τ) (e' τ) = (-1 : ℝ) * qNormSq (1 : Matrix (Fin 2) (Fin 2) ℝ) (e τ) +
          qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (e τ) * b τ) ∧
      qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (e t) =
        Real.exp ((-1 : ℝ) * t) * qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (e 0) +
          ∫ τ in (0 : ℝ)..t, Real.exp ((-1 : ℝ) * (t - τ)) * b τ := by
  dsimp only
  let e : ℝ → Fin 2 → ℝ := fun τ ↦ ![(1 + τ) * Real.exp (-τ), 0]
  let e' : ℝ → Fin 2 → ℝ := fun τ ↦ ![-τ * Real.exp (-τ), 0]
  let b : ℝ → ℝ := fun τ ↦ Real.exp (-τ)
  have hnorm : ∀ τ : ℝ, 0 ≤ τ →
      qNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) (e τ) = (1 + τ) * Real.exp (-τ) := fun τ hτ ↦ by
    rw [qNorm_def, qNormSq_one, show dotProduct (e τ) (e τ) = ((1 + τ) * Real.exp (-τ)) ^ 2 by
      simp [e, dotProduct, Fin.sum_univ_two]; ring,
      Real.sqrt_sq (mul_nonneg (by linarith) (Real.exp_pos _).le)]
  refine ⟨fun τ _ ↦ hasDerivAt_pi.mpr fun i ↦ ?_, fun τ hτ ↦ ?_, ?_⟩
  · fin_cases i
    · change HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.exp (-s)) (-τ * Real.exp (-τ)) τ
      exact (((hasDerivAt_id τ).const_add (1 : ℝ)).fun_mul
        (hasDerivAt_id τ).fun_neg.exp).congr_deriv (by dsimp only [id]; ring)
    · simpa [e, e'] using hasDerivAt_const τ (0 : ℝ)
  · rw [qNormSq_one, hnorm τ hτ.1]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, add_zero]; ring
  · rw [hnorm t ht, hnorm 0 le_rfl,
      integral_congr (g := fun _ ↦ Real.exp (-t)) fun τ _ ↦ by
        dsimp only [b]; rw [← Real.exp_add]; congr 1; ring,
      integral_const, smul_eq_mul, sub_zero, add_zero, neg_zero, Real.exp_zero, mul_one,
      neg_one_mul]; ring

end Witnesses

end Matrix
