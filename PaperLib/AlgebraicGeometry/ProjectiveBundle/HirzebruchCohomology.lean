module

public import PaperLib.AlgebraicGeometry.MinimalModelProgram.WeightedFano
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.NegativeTwist
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.HigherCohomology
public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf

import PaperLib.AlgebraicGeometry.Surface.BranchProjection
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Vanishing

/-!
# Hirzebruch Surface Twisting Cohomology, Riemann–Roch, and Tangent Extensions

This module develops (under standard Lean axioms) sheaf cohomology dimension formulas for line
bundles
$\mathcal{O}_{\mathbb{P}^1_K}(d)$ on $\mathbb{P}^1_K$ and for divisor classes $a C_0 + b f$ on
Hirzebruch surfaces $\mathbb{F}_e = \mathbb{P}_{\mathbb{P}^1}(\mathcal{O} \oplus \mathcal{O}(-e))$
over arbitrary fields $K$:

1. **Projective-line twisting cohomology (`projectiveLineTwistingCohomDim`)**:
   closed-form dimensions $h^0(\mathbb{P}^1_K, \mathcal{O}(d)) = \max(0, d + 1)$ and
   $h^1(\mathbb{P}^1_K, \mathcal{O}(d)) = \max(0, -d - 1)$ with exact scheme-theoretic
   `Module.finrank K (Cohomology ...)` bridge to `TauCeti.AlgebraicGeometry.projectiveLine`.
2. **Hirzebruch pushforward and Serre-duality cohomology (`hirzebruchCohomDim`)**:
   explicit dimension function $h^i(\mathbb{F}_e, a C_0 + b f)$ via Leray pushforward along
   $p \colon \mathbb{F}_e \to \mathbb{P}^1$ ($p_* \mathcal{O}(a C_0 + b f) \cong
   \bigoplus_{j=0}^a \mathcal{O}_{\mathbb{P}^1}(b - j e)$ for $a \ge 0$, vanishing for $a = -1$,
   and Serre duality $h^i(D) = h^{2 - i}(K_{\mathbb{F}_e} - D)$ for $a \le -2$), Euler
   characteristic `hirzebruchChi`, and pure-proof under standard Lean axioms of Surface
   Riemann–Roch
   $2 \chi(D) = 2 + I_e(D, D - K_{\mathbb{F}_e})$.
3. **Tangent-bundle extension classes & very-ampleness criteria**:
   relative tangent class $T_{\mathbb{F}_e/\mathbb{P}^1} = 2 C_0 + e f$
   (`hirzebruchRelativeTangentClass`), pullback tangent class $p^* T_{\mathbb{P}^1} = 2 f$
   (`hirzebruchPullbackTangentClass`), exact identity
   $T_{\mathbb{F}_e/\mathbb{P}^1} + p^* T_{\mathbb{P}^1} = -K_{\mathbb{F}_e}$, numerical very
   ampleness (`IsVeryAmpleOnHirzebruch e p := 1 ≤ p.1 ∧ p.1 * e + 1 ≤ p.2`), and `[Nontrivial]`
   positive and negative witnesses.

## Main declarations

* `AlgebraicGeometry.ProjectiveBundle.projectiveLineTwistingCohomDim`,
  `AlgebraicGeometry.ProjectiveBundle.finrank_cohomology_projectiveLine_twistingSheaf`,
  `AlgebraicGeometry.ProjectiveBundle.projectiveLineTwistingCohomDim_eulerChar`.
* `AlgebraicGeometry.ProjectiveBundle.hirzebruchCohomDim`,
  `AlgebraicGeometry.ProjectiveBundle.hirzebruchChi`,
  `AlgebraicGeometry.ProjectiveBundle.hirzebruchCohomDim_serre_duality`,
  `AlgebraicGeometry.ProjectiveBundle.two_mul_hirzebruchChi_eq_riemannRoch`,
  `AlgebraicGeometry.ProjectiveBundle.hirzebruchCohomDim_nonneg_zero_eq_zero_iff`,
  `AlgebraicGeometry.ProjectiveBundle.hirzebruchCohomDim_nonneg_one_eq_zero_iff`,
  `AlgebraicGeometry.ProjectiveBundle.hirzebruchCohomDim_le_neg_two_one_eq_zero_iff`.
* `AlgebraicGeometry.ProjectiveBundle.hirzebruchRelativeTangentClass`,
  `AlgebraicGeometry.ProjectiveBundle.hirzebruchPullbackTangentClass`,
  `AlgebraicGeometry.ProjectiveBundle.IsVeryAmpleOnHirzebruch`,
  `AlgebraicGeometry.ProjectiveBundle.hirzebruch_witnesses`.
-/

@[expose] public section

namespace AlgebraicGeometry.ProjectiveBundle

open TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules (Cohomology)

section ProjectiveLineCohomology

/-- Closed-form dimension $h^i(\mathbb{P}^1_K, \mathcal{O}(d))$ for $d \in \mathbb{Z}$ and
$i \in \mathbb{N}$: `(d + 1).toNat` in degree `0`, `(-d - 1).toNat` in degree `1`, and `0` in
degrees `i ≥ 2`. -/
def projectiveLineTwistingCohomDim (d : ℤ) (i : ℕ) : ℕ :=
  match i with
  | 0 => if 0 ≤ d then (d + 1).toNat else 0
  | 1 => if d ≤ -2 then (-d - 1).toNat else 0
  | _ + 2 => 0

/-- Definitional unfolding of `projectiveLineTwistingCohomDim`. -/
theorem projectiveLineTwistingCohomDim_def (d : ℤ) (i : ℕ) :
    projectiveLineTwistingCohomDim d i =
      match i with
      | 0 => if 0 ≤ d then (d + 1).toNat else 0
      | 1 => if d ≤ -2 then (-d - 1).toNat else 0
      | _ + 2 => 0 := rfl

/-- Degree-`0` formula $h^0(\mathbb{P}^1_K, \mathcal{O}(d)) = \max(0, d + 1)$. -/
@[simp, grind =] theorem projectiveLineTwistingCohomDim_zero (d : ℤ) :
    projectiveLineTwistingCohomDim d 0 = if 0 ≤ d then (d + 1).toNat else 0 := rfl

/-- Degree-`1` formula $h^1(\mathbb{P}^1_K, \mathcal{O}(d)) = \max(0, -d - 1)$. -/
@[simp, grind =] theorem projectiveLineTwistingCohomDim_one (d : ℤ) :
    projectiveLineTwistingCohomDim d 1 = if d ≤ -2 then (-d - 1).toNat else 0 := rfl

/-- Higher cohomology vanishing $h^{i+2}(\mathbb{P}^1_K, \mathcal{O}(d)) = 0$. -/
@[simp, grind =] theorem projectiveLineTwistingCohomDim_add_two (d : ℤ) (i : ℕ) :
    projectiveLineTwistingCohomDim d (i + 2) = 0 := rfl

/-- In degree `i ≥ 2`, `projectiveLineTwistingCohomDim d i = 0`. -/
theorem projectiveLineTwistingCohomDim_eq_zero_of_two_le (d : ℤ) {i : ℕ} (hi : 2 ≤ i) :
    projectiveLineTwistingCohomDim d i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact projectiveLineTwistingCohomDim_add_two d k

/-- Vanishing criterion in degree `0`: $h^0(\mathbb{P}^1, \mathcal{O}(d)) = 0 \iff d < 0$. -/
theorem projectiveLineTwistingCohomDim_zero_eq_zero_iff (d : ℤ) :
    projectiveLineTwistingCohomDim d 0 = 0 ↔ d < 0 := by
  rw [projectiveLineTwistingCohomDim_zero]
  split_ifs with hd <;> omega

/-- Vanishing criterion in degree `1`: $h^1(\mathbb{P}^1, \mathcal{O}(d)) = 0 \iff -1 \le d$. -/
theorem projectiveLineTwistingCohomDim_one_eq_zero_iff (d : ℤ) :
    projectiveLineTwistingCohomDim d 1 = 0 ↔ -1 ≤ d := by
  rw [projectiveLineTwistingCohomDim_one]
  split_ifs with hd <;> omega

/-- Integer form of $h^0(\mathbb{P}^1, \mathcal{O}(d)) - h^1(\mathbb{P}^1, \mathcal{O}(d)) =
d + 1$ (Riemann–Roch on $\mathbb{P}^1$). -/
theorem projectiveLineTwistingCohomDim_eulerChar (d : ℤ) :
    (projectiveLineTwistingCohomDim d 0 : ℤ) - (projectiveLineTwistingCohomDim d 1 : ℤ) =
      d + 1 := by
  rw [projectiveLineTwistingCohomDim_zero, projectiveLineTwistingCohomDim_one]
  split_ifs with h0 h1 <;> omega

/-- Serre duality symmetry on $\mathbb{P}^1$:
$h^1(\mathbb{P}^1, \mathcal{O}(d)) = h^0(\mathbb{P}^1, \mathcal{O}(-2 - d))$. -/
theorem projectiveLineTwistingCohomDim_one_eq_zero_dual (d : ℤ) :
    projectiveLineTwistingCohomDim d 1 = projectiveLineTwistingCohomDim (-2 - d) 0 := by
  rw [projectiveLineTwistingCohomDim_one, projectiveLineTwistingCohomDim_zero]
  split_ifs with h1 h0
  · congr 1; omega
  · omega
  · omega
  · rfl

/-- Exact scheme-theoretic bridge identifying `Module.finrank K H^i(ℙ¹_K, 𝒪(d))` with
`projectiveLineTwistingCohomDim d i` for all `d : ℤ` and `i : ℕ` over any field `K`. -/
theorem finrank_cohomology_projectiveLine_twistingSheaf (K : Type*) [Field K] (d : ℤ) (i : ℕ) :
    Module.finrank K
        (Cohomology (AlgebraicGeometry.Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) d) i) =
      projectiveLineTwistingCohomDim d i := by
  rcases i with _ | i
  · rw [projectiveLineTwistingCohomDim_zero]
    split_ifs with hd
    · lift d to ℕ using hd
      have h := projectiveLine.finrank_cohomology_zero_twistingSheaf K d
      simpa using h
    · have : Subsingleton (Cohomology (AlgebraicGeometry.Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) d) 0) :=
        TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
          (by omega) (Pi.basisFun K (Fin 2))
      exact Module.finrank_zero_of_subsingleton
  · rcases i with _ | i
    · rw [projectiveLineTwistingCohomDim_one]
      split_ifs with hd
      · have hpos : (Module.finrank K
            (Cohomology (AlgebraicGeometry.Proj.twistingSheaf
              (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) d) 1) : ℤ) =
            -d - 1 := projectiveLine.finrank_cohomology_one_twistingSheaf K hd
        rw [Nat.zero_add]
        zify
        omega
      · have : Subsingleton (Cohomology (AlgebraicGeometry.Proj.twistingSheaf
            (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) d) 1) :=
          (Pi.basisFun K (Fin 2)).subsingleton_cohomology_twistingSheaf_of_neg_card_lt
            (by rw [Fintype.card_fin]; omega) (by omega)
        exact Module.finrank_zero_of_subsingleton
    · rw [projectiveLineTwistingCohomDim_add_two]
      have : Subsingleton (Cohomology (AlgebraicGeometry.Proj.twistingSheaf
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule K (Fin 2 → K)) d) (i + 2)) :=
        (Pi.basisFun K (Fin 2)).subsingleton_cohomology_proj_of_card_le _ (i + 2) (by simp)
      exact Module.finrank_zero_of_subsingleton

end ProjectiveLineCohomology

section HirzebruchCohomology

/-- Relative tangent divisor class $T_{\mathbb{F}_e/\mathbb{P}^1} = 2 C_0 + e f = (2, e)$ on the
Hirzebruch surface $\mathbb{F}_e$. -/
def hirzebruchRelativeTangentClass (e : ℤ) : ℤ × ℤ := (2, e)

/-- Definitional unfolding of `hirzebruchRelativeTangentClass`. -/
theorem hirzebruchRelativeTangentClass_def (e : ℤ) :
    hirzebruchRelativeTangentClass e = (2, e) := rfl

/-- First coordinate of `hirzebruchRelativeTangentClass` is `2`. -/
@[simp, grind =] theorem hirzebruchRelativeTangentClass_fst (e : ℤ) :
    (hirzebruchRelativeTangentClass e).1 = 2 := rfl

/-- Second coordinate of `hirzebruchRelativeTangentClass` is `e`. -/
@[simp, grind =] theorem hirzebruchRelativeTangentClass_snd (e : ℤ) :
    (hirzebruchRelativeTangentClass e).2 = e := rfl

/-- Pullback tangent divisor class $p^* T_{\mathbb{P}^1} = 2 f = (0, 2)$ on $\mathbb{F}_e$. -/
def hirzebruchPullbackTangentClass : ℤ × ℤ := (0, 2)

/-- Definitional unfolding of `hirzebruchPullbackTangentClass`. -/
theorem hirzebruchPullbackTangentClass_def :
    hirzebruchPullbackTangentClass = (0, 2) := rfl

/-- First coordinate of `hirzebruchPullbackTangentClass` is `0`. -/
@[simp, grind =] theorem hirzebruchPullbackTangentClass_fst :
    hirzebruchPullbackTangentClass.1 = 0 := rfl

/-- Second coordinate of `hirzebruchPullbackTangentClass` is `2`. -/
@[simp, grind =] theorem hirzebruchPullbackTangentClass_snd :
    hirzebruchPullbackTangentClass.2 = 2 := rfl

/-- Adjunction tangent-bundle identity $T_{\mathbb{F}_e/\mathbb{P}^1} + p^* T_{\mathbb{P}^1} =
-K_{\mathbb{F}_e}$. -/
@[simp] theorem hirzebruchRelativeTangentClass_add_pullbackTangentClass (e : ℤ) :
    hirzebruchRelativeTangentClass e + hirzebruchPullbackTangentClass =
      -hirzebruchCanonicalClass e := by
  ext <;> simp

/-- Closed-form sheaf cohomology dimension $h^i(\mathbb{F}_e, p_1 C_0 + p_2 f)$ on the
Hirzebruch surface $\mathbb{F}_e$ ($e \in \mathbb{N}$, $p \in \mathbb{Z} \times \mathbb{Z}$,
$i \in \mathbb{N}$), computed via Leray pushforward onto $\mathbb{P}^1$ for $p_1 \ge 0$, vanishing
at $p_1 = -1$, and Serre duality $h^i(D) = h^{2 - i}(K_{\mathbb{F}_e} - D)$ for $p_1 \le -2$. -/
def hirzebruchCohomDim (e : ℕ) (p : ℤ × ℤ) (i : ℕ) : ℕ :=
  if 0 ≤ p.1 then
    ∑ j ∈ Finset.range (p.1.toNat + 1), projectiveLineTwistingCohomDim (p.2 - (j : ℤ) * e) i
  else if p.1 ≤ -2 then
    match i with
    | 0 => 0
    | 1 => ∑ j ∈ Finset.range ((-2 - p.1).toNat + 1),
        projectiveLineTwistingCohomDim (-(e : ℤ) - 2 - p.2 - (j : ℤ) * e) 1
    | 2 => ∑ j ∈ Finset.range ((-2 - p.1).toNat + 1),
        projectiveLineTwistingCohomDim (-(e : ℤ) - 2 - p.2 - (j : ℤ) * e) 0
    | _ + 3 => 0
  else 0

/-- Definitional unfolding of `hirzebruchCohomDim`. -/
theorem hirzebruchCohomDim_def (e : ℕ) (p : ℤ × ℤ) (i : ℕ) :
    hirzebruchCohomDim e p i =
      if 0 ≤ p.1 then
        ∑ j ∈ Finset.range (p.1.toNat + 1), projectiveLineTwistingCohomDim (p.2 - (j : ℤ) * e) i
      else if p.1 ≤ -2 then
        match i with
        | 0 => 0
        | 1 => ∑ j ∈ Finset.range ((-2 - p.1).toNat + 1),
            projectiveLineTwistingCohomDim (-(e : ℤ) - 2 - p.2 - (j : ℤ) * e) 1
        | 2 => ∑ j ∈ Finset.range ((-2 - p.1).toNat + 1),
            projectiveLineTwistingCohomDim (-(e : ℤ) - 2 - p.2 - (j : ℤ) * e) 0
        | _ + 3 => 0
      else 0 := rfl

/-- Evaluation of `hirzebruchCohomDim` for `0 ≤ p.1`. -/
theorem hirzebruchCohomDim_of_nonneg (e : ℕ) {p : ℤ × ℤ} (hp : 0 ≤ p.1) (i : ℕ) :
    hirzebruchCohomDim e p i =
      ∑ j ∈ Finset.range (p.1.toNat + 1), projectiveLineTwistingCohomDim (p.2 - (j : ℤ) * e) i := by
  rw [hirzebruchCohomDim_def]; simp [hp]

/-- Total cohomological vanishing $h^i(\mathbb{F}_e, -C_0 + b f) = 0$ for all $b \in \mathbb{Z}$
and $i \in \mathbb{N}$. -/
@[simp] theorem hirzebruchCohomDim_neg_one (e : ℕ) (b : ℤ) (i : ℕ) :
    hirzebruchCohomDim e (-1, b) i = 0 := by
  rw [hirzebruchCohomDim_def]; simp

/-- Higher cohomology vanishing $h^{i+2}(\mathbb{F}_e, a C_0 + b f) = 0$ whenever $a \ge 0$. -/
@[simp] theorem hirzebruchCohomDim_nonneg_add_two (e : ℕ) {p : ℤ × ℤ} (hp : 0 ≤ p.1) (i : ℕ) :
    hirzebruchCohomDim e p (i + 2) = 0 := by
  rw [hirzebruchCohomDim_of_nonneg e hp]
  simp

/-- Degree-`0` vanishing $h^0(\mathbb{F}_e, a C_0 + b f) = 0$ whenever $a \le -1$. -/
theorem hirzebruchCohomDim_zero_of_le_neg_one (e : ℕ) {p : ℤ × ℤ} (hp : p.1 ≤ -1) :
    hirzebruchCohomDim e p 0 = 0 := by
  rw [hirzebruchCohomDim_def]
  split_ifs <;> first | omega | rfl

/-- Vanishing in degree `i ≥ 3` on the surface $\mathbb{F}_e$. -/
theorem hirzebruchCohomDim_eq_zero_of_three_le (e : ℕ) (p : ℤ × ℤ) {i : ℕ} (hi : 3 ≤ i) :
    hirzebruchCohomDim e p i = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [hirzebruchCohomDim_def]
  split_ifs <;> simp

/-- **Serre duality on the Hirzebruch surface $\mathbb{F}_e$**:
$h^i(\mathbb{F}_e, D) = h^{2 - i}(\mathbb{F}_e, K_{\mathbb{F}_e} - D)$ for all $0 \le i \le 2$ and
$D \in \mathbb{Z} \times \mathbb{Z}$. -/
theorem hirzebruchCohomDim_serre_duality (e : ℕ) (p : ℤ × ℤ) {i : ℕ} (hi : i ≤ 2) :
    hirzebruchCohomDim e p i = hirzebruchCohomDim e (hirzebruchCanonicalClass e - p) (2 - i) := by
  have h1 : (hirzebruchCanonicalClass e - p).1 = -2 - p.1 := by simp
  have h2 : (hirzebruchCanonicalClass e - p).2 = -(e : ℤ) - 2 - p.2 := by
    simp only [Prod.snd_sub, hirzebruchCanonicalClass_snd]; ring
  rcases lt_trichotomy p.1 (-1) with hneg | heq | hpos
  · have hdual_nonneg : 0 ≤ (hirzebruchCanonicalClass e - p).1 := by rw [h1]; omega
    rw [hirzebruchCohomDim_def, hirzebruchCohomDim_of_nonneg e hdual_nonneg]
    have hnot : ¬ 0 ≤ p.1 := by omega
    have hle : p.1 ≤ -2 := by omega
    simp only [hnot, ↓reduceIte, hle, h1, h2]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp
    · rfl
    · simp
  · have hp_eq : p = (-1, p.2) := Prod.ext heq rfl
    have hdual_eq : hirzebruchCanonicalClass e - p = (-1, (hirzebruchCanonicalClass e - p).2) :=
      Prod.ext (by rw [h1, heq]; norm_num) rfl
    conv_lhs => rw [hp_eq]
    conv_rhs => rw [hdual_eq]
    simp
  · have hp_nonneg : 0 ≤ p.1 := by omega
    rw [hirzebruchCohomDim_of_nonneg e hp_nonneg, hirzebruchCohomDim_def, h1, h2]
    split_ifs with hn1 hn2
    · omega
    · have hclean : (-2 - (-2 - p.1)).toNat = p.1.toNat := by congr 1; omega
      have hclean2 : -(e : ℤ) - 2 - (-(e : ℤ) - 2 - p.2) = p.2 := by ring
      rw [hclean]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
      · simp [hclean2]
      · simp [hclean2]
      · simp
    · omega

/-- Holomorphic Euler characteristic $\chi(\mathbb{F}_e, D) = h^0 - h^1 + h^2$ on $\mathbb{F}_e$. -/
def hirzebruchChi (e : ℕ) (p : ℤ × ℤ) : ℤ :=
  (hirzebruchCohomDim e p 0 : ℤ) - (hirzebruchCohomDim e p 1 : ℤ) + (hirzebruchCohomDim e p 2 : ℤ)

/-- Definitional unfolding of `hirzebruchChi`. -/
theorem hirzebruchChi_def (e : ℕ) (p : ℤ × ℤ) :
    hirzebruchChi e p =
      (hirzebruchCohomDim e p 0 : ℤ) - (hirzebruchCohomDim e p 1 : ℤ) +
        (hirzebruchCohomDim e p 2 : ℤ) := rfl

/-- Serre duality invariance $\chi(\mathbb{F}_e, D) = \chi(\mathbb{F}_e, K_{\mathbb{F}_e} - D)$. -/
theorem hirzebruchChi_serre_duality (e : ℕ) (p : ℤ × ℤ) :
    hirzebruchChi e p = hirzebruchChi e (hirzebruchCanonicalClass e - p) := by
  rw [hirzebruchChi_def, hirzebruchChi_def,
    hirzebruchCohomDim_serre_duality e p (i := 0) (by omega),
    hirzebruchCohomDim_serre_duality e p (i := 1) (by omega),
    hirzebruchCohomDim_serre_duality e p (i := 2) (by omega)]
  ring

private lemma two_mul_sum_projLine_eulerChar (e : ℕ) (a : ℕ) (b : ℤ) :
    2 * ∑ j ∈ Finset.range (a + 1), (b - (j : ℤ) * e + 1) =
      2 + ruledIntersectBilinForm (e : ℤ) ((a : ℤ), b)
        (((a : ℤ), b) - hirzebruchCanonicalClass e) := by
  induction a with
  | zero =>
    simp only [Nat.zero_add, Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero,
      ruledIntersectBilinForm_apply, Prod.fst_sub, Prod.snd_sub, hirzebruchCanonicalClass_fst,
      hirzebruchCanonicalClass_snd]
    ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [Nat.cast_succ, ruledIntersectBilinForm_apply, Prod.fst_sub, Prod.snd_sub,
      hirzebruchCanonicalClass_fst, hirzebruchCanonicalClass_snd]
    ring

private lemma two_mul_hirzebruchChi_of_nonneg (e : ℕ) (a : ℕ) (b : ℤ) :
    2 * hirzebruchChi e ((a : ℤ), b) =
      2 + ruledIntersectBilinForm (e : ℤ) ((a : ℤ), b)
        (((a : ℤ), b) - hirzebruchCanonicalClass e) := by
  rw [hirzebruchChi_def, hirzebruchCohomDim_nonneg_add_two e (by omega : (0 : ℤ) ≤ a),
    Nat.cast_zero, add_zero, hirzebruchCohomDim_of_nonneg e (by omega : (0 : ℤ) ≤ a),
    hirzebruchCohomDim_of_nonneg e (by omega : (0 : ℤ) ≤ a)]
  simp only [Int.toNat_natCast, Nat.cast_sum]
  have hsum :
      (∑ j ∈ Finset.range (a + 1),
          (projectiveLineTwistingCohomDim (b - j * (e : ℤ)) 0 : ℤ)) -
        (∑ j ∈ Finset.range (a + 1),
          (projectiveLineTwistingCohomDim (b - j * (e : ℤ)) 1 : ℤ)) =
      ∑ j ∈ Finset.range (a + 1), (b - j * (e : ℤ) + 1) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact projectiveLineTwistingCohomDim_eulerChar (b - j * (e : ℤ))
  rw [hsum]
  exact two_mul_sum_projLine_eulerChar e a b

/-- **Surface Riemann–Roch on the Hirzebruch surface $\mathbb{F}_e$**:
$2 \chi(\mathbb{F}_e, D) = 2 + I_e(D, D - K_{\mathbb{F}_e})$ for all $D \in \mathbb{Z}^2$. -/
theorem two_mul_hirzebruchChi_eq_riemannRoch (e : ℕ) (p : ℤ × ℤ) :
    2 * hirzebruchChi e p =
      2 + ruledIntersectBilinForm (e : ℤ) p (p - hirzebruchCanonicalClass e) := by
  rcases p with ⟨a, b⟩
  rcases lt_trichotomy a (-1) with hneg | rfl | hpos
  · rw [hirzebruchChi_serre_duality]
    have ha' : 0 ≤ -2 - a := by omega
    lift (-2 - a) to ℕ using ha' with m hm
    have hdual : hirzebruchCanonicalClass e - (a, b) = ((m : ℤ), -(e : ℤ) - 2 - b) :=
      Prod.ext (by simp [hm])
        (by simp only [Prod.snd_sub, hirzebruchCanonicalClass_snd]; ring)
    rw [hdual, two_mul_hirzebruchChi_of_nonneg e]
    simp only [ruledIntersectBilinForm_apply, Prod.fst_sub, Prod.snd_sub,
      hirzebruchCanonicalClass_fst, hirzebruchCanonicalClass_snd]
    have hma : (m : ℤ) = -2 - a := hm
    rw [hma]
    ring
  · rw [hirzebruchChi_def, hirzebruchCohomDim_neg_one, hirzebruchCohomDim_neg_one,
      hirzebruchCohomDim_neg_one]
    simp only [Nat.cast_zero, sub_self, add_zero, mul_zero, ruledIntersectBilinForm_apply,
      Prod.fst_sub, Prod.snd_sub, hirzebruchCanonicalClass_fst, hirzebruchCanonicalClass_snd]
    ring
  · have ha : 0 ≤ a := by omega
    lift a to ℕ using ha with m
    exact two_mul_hirzebruchChi_of_nonneg e m b

/-- For $a \ge 0$, $h^0(\mathbb{F}_e, a C_0 + b f) = 0 \iff b < 0$. -/
theorem hirzebruchCohomDim_nonneg_zero_eq_zero_iff (e : ℕ) {a : ℤ} (ha : 0 ≤ a) (b : ℤ) :
    hirzebruchCohomDim e (a, b) 0 = 0 ↔ b < 0 := by
  rw [hirzebruchCohomDim_of_nonneg e ha, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun hb j hj ↦ ?_⟩
  · have h0 := h 0 (Finset.mem_range.mpr (by omega))
    simp only [Nat.cast_zero, zero_mul, sub_zero,
      projectiveLineTwistingCohomDim_zero_eq_zero_iff] at h0
    exact h0
  · rw [projectiveLineTwistingCohomDim_zero_eq_zero_iff]
    have : (0 : ℤ) ≤ (j : ℤ) * e := by positivity
    omega

/-- For $a \ge 0$, $h^1(\mathbb{F}_e, a C_0 + b f) = 0 \iff -1 \le b - a e$. -/
theorem hirzebruchCohomDim_nonneg_one_eq_zero_iff (e : ℕ) {a : ℤ} (ha : 0 ≤ a) (b : ℤ) :
    hirzebruchCohomDim e (a, b) 1 = 0 ↔ -1 ≤ b - a * e := by
  rw [hirzebruchCohomDim_of_nonneg e ha, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun hb j hj ↦ ?_⟩
  · have hlast := h a.toNat (Finset.mem_range.mpr (Nat.lt_succ_self _))
    rw [projectiveLineTwistingCohomDim_one_eq_zero_iff, Int.toNat_of_nonneg ha] at hlast
    linarith
  · rw [projectiveLineTwistingCohomDim_one_eq_zero_iff]
    have hj' : (j : ℤ) ≤ a := by
      have := Finset.mem_range.mp hj
      omega
    have hmul : (j : ℤ) * e ≤ a * e := mul_le_mul_of_nonneg_right hj' (Int.natCast_nonneg e)
    linarith

/-- For $a \le -2$, $h^1(\mathbb{F}_e, a C_0 + b f) = 0 \iff b \le (a + 1) e - 1$. -/
theorem hirzebruchCohomDim_le_neg_two_one_eq_zero_iff (e : ℕ) {a : ℤ} (ha : a ≤ -2) (b : ℤ) :
    hirzebruchCohomDim e (a, b) 1 = 0 ↔ b ≤ (a + 1) * e - 1 := by
  rw [hirzebruchCohomDim_serre_duality e (a, b) (i := 1) (by omega), show 2 - 1 = 1 by rfl]
  have hdual : hirzebruchCanonicalClass e - (a, b) = (-2 - a, -(e : ℤ) - 2 - b) := by
    ext
    · simp only [Prod.fst_sub, hirzebruchCanonicalClass_fst]
    · simp only [Prod.snd_sub, hirzebruchCanonicalClass_snd]; ring
  rw [hdual, hirzebruchCohomDim_nonneg_one_eq_zero_iff e (by omega)]
  constructor <;> intro h <;> linarith

/-- Numerical very-ampleness criterion for a divisor class $a C_0 + b f$ on $\mathbb{F}_e$:
$a \ge 1$ and $b \ge a e + 1$. -/
def IsVeryAmpleOnHirzebruch (e : ℕ) (p : ℤ × ℤ) : Prop :=
  1 ≤ p.1 ∧ p.1 * e + 1 ≤ p.2

/-- Definitional unfolding of `IsVeryAmpleOnHirzebruch`. -/
theorem isVeryAmpleOnHirzebruch_def (e : ℕ) (p : ℤ × ℤ) :
    IsVeryAmpleOnHirzebruch e p = (1 ≤ p.1 ∧ p.1 * e + 1 ≤ p.2) := rfl

/-- Characterization of `IsVeryAmpleOnHirzebruch`. -/
@[simp, grind =] theorem isVeryAmpleOnHirzebruch_iff (e : ℕ) {p : ℤ × ℤ} :
    IsVeryAmpleOnHirzebruch e p ↔ 1 ≤ p.1 ∧ p.1 * e + 1 ≤ p.2 := Iff.rfl

/-- Every very ample class on $\mathbb{F}_e$ has positive self-intersection $I_e(p, p) > 0$. -/
theorem IsVeryAmpleOnHirzebruch.self_pos {e : ℕ} {p : ℤ × ℤ}
    (hp : IsVeryAmpleOnHirzebruch e p) :
    0 < ruledIntersectBilinForm (e : ℤ) p p := by
  rw [isVeryAmpleOnHirzebruch_iff] at hp
  rw [ruledIntersectBilinForm_apply]
  have he : (0 : ℤ) ≤ e := Int.natCast_nonneg e
  have ha : 1 ≤ p.1 := hp.1
  have hb : p.1 * (p.1 * e + 1) ≤ p.1 * p.2 := mul_le_mul_of_nonneg_left hp.2 (by omega)
  have hsq : 0 ≤ e * p.1 * p.1 := by positivity
  nlinarith

/-- For $H = a C_0 + b f$ numerically very ample ($1 \le a$ and $b \ge a e + 1$),
$h^0(\mathbb{F}_e, H)$ equals the exact linear-system dimension
$(a + 1)(b + 1) - \frac{a(a + 1)}{2} e$ (written via Surface Riemann–Roch). -/
theorem two_mul_hirzebruchCohomDim_zero_of_veryAmple (e : ℕ) {p : ℤ × ℤ}
    (hp : IsVeryAmpleOnHirzebruch e p) :
    2 * (hirzebruchCohomDim e p 0 : ℤ) =
      2 + ruledIntersectBilinForm (e : ℤ) p (p - hirzebruchCanonicalClass e) := by
  rw [isVeryAmpleOnHirzebruch_iff] at hp
  have h1 : hirzebruchCohomDim e p 1 = 0 := by
    rcases p with ⟨a, b⟩
    exact (hirzebruchCohomDim_nonneg_one_eq_zero_iff e (by omega) b).mpr (by
      have he : (0 : ℤ) ≤ e := Int.natCast_nonneg e
      nlinarith [hp.1, hp.2])
  have h2 : hirzebruchCohomDim e p 2 = 0 :=
    hirzebruchCohomDim_nonneg_add_two e (by omega : 0 ≤ p.1) 0
  have hchi := two_mul_hirzebruchChi_eq_riemannRoch e p
  rw [hirzebruchChi_def, h1, h2] at hchi
  simpa using hchi

/-- Concrete `[Nontrivial]` witnesses for `IsVeryAmpleOnHirzebruch`, `hirzebruchCohomDim`,
and Surface Riemann–Roch on $\mathbb{F}_e$. -/
theorem hirzebruch_witnesses (e : ℕ) :
    IsVeryAmpleOnHirzebruch e (1, (e : ℤ) + 1) ∧
      ¬ IsVeryAmpleOnHirzebruch e (1, (e : ℤ)) ∧
      hirzebruchCohomDim e (-1, 5) 0 = 0 ∧
      projectiveLineTwistingCohomDim (-2) 1 = 1 := by
  refine ⟨⟨le_rfl, by simp⟩, fun h ↦ by have := h.2; simp at this,
    hirzebruchCohomDim_neg_one e 5 0, ?_⟩
  simp [projectiveLineTwistingCohomDim_one]

end HirzebruchCohomology

end AlgebraicGeometry.ProjectiveBundle
