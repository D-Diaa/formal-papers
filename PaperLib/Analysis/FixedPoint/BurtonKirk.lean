module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.MetricSpace.Contracting

import TauCeti.Analysis.Convex.SchauderFixedPoint

/-!
# The Burton--Kirk Fixed-Point Theorem

This module formalizes the Burton--Kirk fixed-point theorem of Krasnosel'skii--Schaefer type for
sums $A + B$ on a real Banach space $E$, where $A : E \to E$ is a strict contraction and
$B : E \to E$ is continuous and completely continuous (sending bounded sets to relatively compact
sets).

## Main declarations

- `burtonKirkSet`, `burtonKirkSet_def`, `mem_burtonKirkSet_iff`: the Burton--Kirk homotopy
  solution set $\{w \in E \mid \exists \lambda \in (0, 1),\, w = \lambda A(\lambda^{-1} w) +
  \lambda B(w)\}$.
- `contractingSubResolve`, `contractingSubResolve_def`, `contractingSubResolve_eq_add`,
  `contractingSubResolve_unique`, `contractingSubResolve_eq_self_iff`,
  `lipschitzWith_contractingSubResolve`, `continuous_contractingSubResolve`: the contraction
  resolvent $(I - A)^{-1}(z)$ assigning to $z \in E$ the unique fixed point of $x \mapsto A(x) + z$
  via `ContractingWith.fixedPoint`, together with its $(1 - k)^{-1}$-Lipschitz estimate.
- `eq_smul_contractingSubResolve_iff`, `burtonKirkSet_eq_schaeferSet`: equivalence between the
  Burton--Kirk homotopy equation and the Schaefer homotopy equation for $(I - A)^{-1} \circ B$.
- `exists_fixedPt_add_or_not_isBounded_burtonKirk`, `exists_fixedPt_add_of_isBounded_burtonKirk`:
  the Burton--Kirk fixed-point theorem on a real Banach space via `TauCeti.schaeferFixedPoint`.
- `burtonKirk_cos_witness`, `burtonKirk_banach_witness`, `not_burtonKirk_of_nonexpansive`,
  `not_burtonKirk_without_boundedness`: positive realizations on $\mathbb{R}$ and arbitrary real
  Banach spaces, together with sharpness counterexamples showing that neither strict contraction
  ($k < 1$) nor boundedness of `burtonKirkSet A B` can be dropped.
-/

@[expose] public section

section BurtonKirkSet

/-- The Burton--Kirk homotopy solution set
$\{w \in E \mid \exists \lambda \in (0, 1),\, w = \lambda A(\lambda^{-1} w) + \lambda B(w)\}$
in a real vector space $E$. -/
def burtonKirkSet {E : Type*} [AddCommGroup E] [Module ℝ E] (A B : E → E) : Set E :=
  {w : E | ∃ lam ∈ Set.Ioo (0 : ℝ) 1, w = lam • A (lam⁻¹ • w) + lam • B w}

/-- Definitional equality expanding `burtonKirkSet A B`. -/
lemma burtonKirkSet_def {E : Type*} [AddCommGroup E] [Module ℝ E] (A B : E → E) :
    burtonKirkSet A B =
      {w : E | ∃ lam ∈ Set.Ioo (0 : ℝ) 1, w = lam • A (lam⁻¹ • w) + lam • B w} :=
  rfl

/-- Membership characterization for `burtonKirkSet A B`. -/
@[simp, grind =]
lemma mem_burtonKirkSet_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : E → E} {w : E} :
    w ∈ burtonKirkSet A B ↔
      ∃ lam ∈ Set.Ioo (0 : ℝ) 1, w = lam • A (lam⁻¹ • w) + lam • B w :=
  Iff.rfl

end BurtonKirkSet

section ContractionResolvent

open scoped NNReal

private lemma contractingWith_add_const {E : Type*} [NormedAddCommGroup E] {k : ℝ≥0}
    {A : E → E} (hA : ContractingWith k A) (z : E) :
    ContractingWith k (fun x ↦ A x + z) :=
  ⟨hA.1, fun x y ↦ by simpa only [edist_add_right] using hA.2 x y⟩

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {k : ℝ≥0}

/-- The contraction resolvent $(I - A)^{-1}(z)$ on a complete normed additive commutative group
$E$: given a strict contraction $A : E \to E$, `contractingSubResolve A hA z` is the unique
fixed point of $x \mapsto A(x) + z$ constructed via `ContractingWith.fixedPoint`. -/
noncomputable def contractingSubResolve (A : E → E) (hA : ContractingWith k A) (z : E) : E :=
  ContractingWith.fixedPoint (fun x ↦ A x + z)
    ⟨hA.1, fun x y ↦ by simpa only [edist_add_right] using hA.2 x y⟩

/-- Definitional equality expanding `contractingSubResolve A hA z` via
`ContractingWith.fixedPoint`. -/
lemma contractingSubResolve_def (A : E → E) (hA : ContractingWith k A) (z : E) :
    contractingSubResolve A hA z =
      ContractingWith.fixedPoint (fun x ↦ A x + z)
        ⟨hA.1, fun x y ↦ by simpa only [edist_add_right] using hA.2 x y⟩ :=
  rfl

/-- Fixed-point equation satisfied by the contraction resolvent:
`contractingSubResolve A hA z = A (contractingSubResolve A hA z) + z`. -/
theorem contractingSubResolve_eq_add {A : E → E} (hA : ContractingWith k A) (z : E) :
    contractingSubResolve A hA z = A (contractingSubResolve A hA z) + z :=
  ((contractingWith_add_const hA z).fixedPoint_isFixedPt).eq.symm

/-- Uniqueness of the contraction resolvent: any $x \in E$ solving $x = A(x) + z$ equals
`contractingSubResolve A hA z`. -/
theorem contractingSubResolve_unique {A : E → E} (hA : ContractingWith k A) {z x : E}
    (hx : x = A x + z) : x = contractingSubResolve A hA z :=
  (contractingWith_add_const hA z).fixedPoint_unique hx.symm

/-- Equivalence characterizing `contractingSubResolve A hA z = x` as $x = A(x) + z$. -/
theorem contractingSubResolve_eq_self_iff {A : E → E} (hA : ContractingWith k A) {z x : E} :
    contractingSubResolve A hA z = x ↔ x = A x + z :=
  ⟨fun h ↦ h ▸ contractingSubResolve_eq_add hA z,
    fun h ↦ (contractingSubResolve_unique hA h).symm⟩

/-- Lipschitz estimate for the contraction resolvent: if $A$ is `ContractingWith k`, then
`contractingSubResolve A hA` is `LipschitzWith (1 - k)⁻¹`. -/
theorem lipschitzWith_contractingSubResolve {A : E → E} (hA : ContractingWith k A) :
    LipschitzWith (1 - k)⁻¹ (contractingSubResolve A hA) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  have hlip := (contractingWith_add_const hA z₁).fixedPoint_lipschitz_in_map
    (contractingWith_add_const hA z₂) (C := dist z₁ z₂) fun w ↦ by rw [dist_add_left]
  rw [NNReal.coe_inv, NNReal.coe_sub hA.1.le, NNReal.coe_one, ← div_eq_inv_mul]
  exact hlip

/-- Continuity of the contraction resolvent `contractingSubResolve A hA`. -/
theorem continuous_contractingSubResolve {A : E → E} (hA : ContractingWith k A) :
    Continuous (contractingSubResolve A hA) :=
  (lipschitzWith_contractingSubResolve hA).continuous

end ContractionResolvent

section BurtonKirkTheorem

open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℝ≥0}

/-- Equivalence bridging the Schaefer homotopy equation $u = \lambda (I - A)^{-1}(B(u))$ and the
Burton--Kirk homotopy equation $u = \lambda A(\lambda^{-1} u) + \lambda B(u)$ for
$\lambda \in (0, 1)$. -/
theorem eq_smul_contractingSubResolve_iff {A : E → E} (hA : ContractingWith k A) (B : E → E)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (u : E) :
    u = lam • contractingSubResolve A hA (B u) ↔ u = lam • A (lam⁻¹ • u) + lam • B u := by
  have hlam_ne : lam ≠ 0 := hlam.1.ne'
  constructor
  · intro hu
    have hinv : lam⁻¹ • u = contractingSubResolve A hA (B u) := by
      nth_rw 1 [hu]
      rw [smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    calc
      u = lam • contractingSubResolve A hA (B u) := hu
      _ = lam • (A (contractingSubResolve A hA (B u)) + B u) := by
          rw [← contractingSubResolve_eq_add hA (B u)]
      _ = lam • A (lam⁻¹ • u) + lam • B u := by rw [smul_add, ← hinv]
  · intro hu
    have hres : lam⁻¹ • u = A (lam⁻¹ • u) + B u := by
      nth_rw 1 [hu]
      rw [← smul_add, smul_smul, inv_mul_cancel₀ hlam_ne, one_smul]
    have huniq := contractingSubResolve_unique hA hres
    calc
      u = lam • (lam⁻¹ • u) := by rw [smul_smul, mul_inv_cancel₀ hlam_ne, one_smul]
      _ = lam • contractingSubResolve A hA (B u) := by rw [huniq]

/-- Set identity equating `burtonKirkSet A B` with the Schaefer homotopy solution set of
$(I - A)^{-1} \circ B$. -/
theorem burtonKirkSet_eq_schaeferSet {A : E → E} (hA : ContractingWith k A) (B : E → E) :
    burtonKirkSet A B =
      {u : E | ∃ lam ∈ Set.Ioo (0 : ℝ) 1, u = lam • contractingSubResolve A hA (B u)} := by
  ext u
  simp only [mem_burtonKirkSet_iff, Set.mem_ofPred_eq]
  exact exists_congr fun lam ↦ and_congr_right fun hlam ↦
    (eq_smul_contractingSubResolve_iff hA B hlam u).symm

/-- **Burton--Kirk Fixed-Point Theorem** (alternative form): on a real Banach space $E$, if
$A : E \to E$ is a strict contraction (`ContractingWith k A`) and $B : E \to E$ is continuous and
maps bounded sets to relatively compact sets, then either $A + B$ has a fixed point
$w = A(w) + B(w)$ or `burtonKirkSet A B` is unbounded. -/
theorem exists_fixedPt_add_or_not_isBounded_burtonKirk {A B : E → E} (hA : ContractingWith k A)
    (hB_cont : Continuous B)
    (hB_comp : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (B '' s))) :
    (∃ w : E, w = A w + B w) ∨ ¬ Bornology.IsBounded (burtonKirkSet A B) := by
  by_cases hbdd : Bornology.IsBounded (burtonKirkSet A B)
  · left
    let T : E → E := fun u ↦ contractingSubResolve A hA (B u)
    have hT_cont : Continuous T := (continuous_contractingSubResolve hA).comp hB_cont
    have hT_comp : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (T '' s)) := by
      intro s hs
      have hK₀ : IsCompact (closure (B '' s)) := hB_comp s hs
      have hK₁ : IsCompact (contractingSubResolve A hA '' closure (B '' s)) :=
        hK₀.image (continuous_contractingSubResolve hA)
      refine hK₁.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK₁.isClosed)
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨B x, subset_closure ⟨x, hx, rfl⟩, rfl⟩
    have hT_bdd : Bornology.IsBounded {u : E | ∃ θ ∈ Set.Ioo (0 : ℝ) 1, u = θ • T u} := by
      rwa [← burtonKirkSet_eq_schaeferSet hA B]
    obtain ⟨w, hw⟩ := TauCeti.schaeferFixedPoint hT_cont hT_comp hT_bdd
    exact ⟨w, (contractingSubResolve_eq_self_iff hA).mp hw⟩
  · exact Or.inr hbdd

/-- **Burton--Kirk Fixed-Point Theorem**: on a real Banach space $E$, if $A : E \to E$ is a strict
contraction (`ContractingWith k A`), $B : E \to E$ is continuous and maps bounded sets to
relatively compact sets, and `burtonKirkSet A B` is bounded, then there exists $w \in E$ such
that $w = A(w) + B(w)$. -/
theorem exists_fixedPt_add_of_isBounded_burtonKirk {A B : E → E} (hA : ContractingWith k A)
    (hB_cont : Continuous B)
    (hB_comp : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (B '' s)))
    (hbdd : Bornology.IsBounded (burtonKirkSet A B)) :
    ∃ w : E, w = A w + B w :=
  (exists_fixedPt_add_or_not_isBounded_burtonKirk hA hB_cont hB_comp).resolve_right
    (not_not.mpr hbdd)

end BurtonKirkTheorem

section BurtonKirkWitnesses

open scoped NNReal

/-- Positive non-vacuity witness on $\mathbb{R}$: with $A(x) = \frac{1}{2} x$ and
$B(x) = \cos x$, all hypotheses of `exists_fixedPt_add_of_isBounded_burtonKirk` hold (with
`burtonKirkSet A B` bounded inside $[-2, 2]$), yielding a solution $w = \frac{1}{2} w + \cos w$. -/
theorem burtonKirk_cos_witness :
    ContractingWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ∧
      Continuous (Real.cos : ℝ → ℝ) ∧
      (∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure (Real.cos '' s))) ∧
      Bornology.IsBounded (burtonKirkSet (fun x : ℝ ↦ (1 / 2 : ℝ) * x) Real.cos) ∧
      ∃ w : ℝ, w = (1 / 2 : ℝ) * w + Real.cos w := by
  have hA : ContractingWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ (1 / 2 : ℝ) * x) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hB_cont : Continuous (Real.cos : ℝ → ℝ) := Real.continuous_cos
  have hB_comp : ∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure (Real.cos '' s)) := by
    intro s _
    refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset isClosed_closure
      (closure_minimal ?_ isClosed_Icc)
    rintro _ ⟨x, -, rfl⟩
    exact ⟨Real.neg_one_le_cos x, Real.cos_le_one x⟩
  have hbdd : Bornology.IsBounded (burtonKirkSet (fun x : ℝ ↦ (1 / 2 : ℝ) * x) Real.cos) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2, fun w hw ↦ ?_⟩
    rw [mem_burtonKirkSet_iff] at hw
    rcases hw with ⟨lam, hlam, hw⟩
    simp only [smul_eq_mul] at hw
    have hlam_ne : lam ≠ 0 := hlam.1.ne'
    have hhw : w = 2 * (lam * Real.cos w) := by
      have hterm : lam * ((1 / 2 : ℝ) * (lam⁻¹ * w)) = (1 / 2 : ℝ) * w := by
        calc
          lam * ((1 / 2 : ℝ) * (lam⁻¹ * w)) = (1 / 2 : ℝ) * ((lam * lam⁻¹) * w) := by ring
          _ = (1 / 2 : ℝ) * w := by rw [mul_inv_cancel₀ hlam_ne, one_mul]
      rw [hterm] at hw
      linarith
    rw [hhw, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hlam.1]
    nlinarith [Real.abs_cos_le_one w, hlam.1, hlam.2]
  exact ⟨hA, hB_cont, hB_comp, hbdd,
    exists_fixedPt_add_of_isBounded_burtonKirk hA hB_cont hB_comp hbdd⟩

/-- Positive non-vacuity witness in an arbitrary real Banach space $E$ with $b_0 \in E$:
taking $A(x) = \frac{1}{2} x$ and $B(x) = (1 + \|x\|)^{-1} b_0$, all hypotheses of
`exists_fixedPt_add_of_isBounded_burtonKirk` hold (with `burtonKirkSet A B` bounded inside
$\overline{B}_{2\|b_0\|}(0)$), producing a fixed point
$w = \frac{1}{2} w + (1 + \|w\|)^{-1} b_0$. -/
theorem burtonKirk_banach_witness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b₀ : E) :
    ContractingWith (1 / 2 : ℝ≥0) (fun x : E ↦ (1 / 2 : ℝ) • x) ∧
      Continuous (fun x : E ↦ (1 + ‖x‖)⁻¹ • b₀) ∧
      (∀ s : Set E, Bornology.IsBounded s →
        IsCompact (closure ((fun x : E ↦ (1 + ‖x‖)⁻¹ • b₀) '' s))) ∧
      Bornology.IsBounded (burtonKirkSet (fun x : E ↦ (1 / 2 : ℝ) • x)
        (fun x : E ↦ (1 + ‖x‖)⁻¹ • b₀)) ∧
      ∃ w : E, w = (1 / 2 : ℝ) • w + (1 + ‖w‖)⁻¹ • b₀ := by
  let A : E → E := fun x ↦ (1 / 2 : ℝ) • x
  let B : E → E := fun x ↦ (1 + ‖x‖)⁻¹ • b₀
  have hA : ContractingWith (1 / 2 : ℝ≥0) A := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hB_cont : Continuous B :=
    ((continuous_const.add continuous_norm).inv₀ fun x ↦
      (by linarith [norm_nonneg x] : 1 + ‖x‖ ≠ 0)).smul continuous_const
  have hB_comp : ∀ s : Set E, Bornology.IsBounded s → IsCompact (closure (B '' s)) := by
    intro s _
    have hK : IsCompact ((fun t : ℝ ↦ t • b₀) '' Set.Icc (0 : ℝ) 1) :=
      isCompact_Icc.image (continuous_id.smul continuous_const)
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
    rintro _ ⟨x, -, rfl⟩
    have hx_nonneg : 0 ≤ (1 + ‖x‖)⁻¹ := inv_nonneg.mpr (by linarith [norm_nonneg x])
    have hx_le : (1 + ‖x‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])
    exact ⟨(1 + ‖x‖)⁻¹, ⟨hx_nonneg, hx_le⟩, rfl⟩
  have hbdd : Bornology.IsBounded (burtonKirkSet A B) := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨2 * ‖b₀‖, fun w hw ↦ ?_⟩
    rw [mem_burtonKirkSet_iff] at hw
    rcases hw with ⟨lam, hlam, hw⟩
    have hlam_ne : lam ≠ 0 := hlam.1.ne'
    have hterm : lam • A (lam⁻¹ • w) = (1 / 2 : ℝ) • w := by
      dsimp only [A]
      rw [smul_smul, smul_smul, mul_comm lam (1 / 2 : ℝ), mul_assoc, mul_inv_cancel₀ hlam_ne,
        mul_one]
    rw [hterm] at hw
    have hhalf : w - (1 / 2 : ℝ) • w = (1 / 2 : ℝ) • w := by
      calc
        w - (1 / 2 : ℝ) • w = (1 : ℝ) • w - (1 / 2 : ℝ) • w := by rw [one_smul]
        _ = (1 - 1 / 2 : ℝ) • w := by rw [sub_smul]
        _ = (1 / 2 : ℝ) • w := by norm_num
    have hw_eq : w = (2 * lam) • B w := by
      have hw_half : (1 / 2 : ℝ) • w = lam • B w := by
        rw [← hhalf]
        exact sub_eq_iff_eq_add'.mpr hw
      calc
        w = (2 : ℝ) • ((1 / 2 : ℝ) • w) := by rw [smul_smul]; norm_num
        _ = (2 : ℝ) • (lam • B w) := by rw [hw_half]
        _ = (2 * lam) • B w := by rw [smul_smul]
    have hB_norm : ‖B w‖ ≤ ‖b₀‖ := by
      dsimp only [B]
      have hw_nonneg : 0 ≤ (1 + ‖w‖)⁻¹ := inv_nonneg.mpr (by linarith [norm_nonneg w])
      rw [norm_smul, Real.norm_of_nonneg hw_nonneg]
      have hle1 : (1 + ‖w‖)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [norm_nonneg w])
      calc
        (1 + ‖w‖)⁻¹ * ‖b₀‖ ≤ 1 * ‖b₀‖ := mul_le_mul_of_nonneg_right hle1 (norm_nonneg b₀)
        _ = ‖b₀‖ := one_mul ‖b₀‖
    rw [hw_eq, norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) hlam.1.le)]
    nlinarith [norm_nonneg b₀, hlam.1, hlam.2]
  exact ⟨hA, hB_cont, hB_comp, hbdd,
    exists_fixedPt_add_of_isBounded_burtonKirk hA hB_cont hB_comp hbdd⟩

/-- Sharpness counterexample showing that strict contraction ($k < 1$) cannot be relaxed to
nonexpansiveness ($k = 1$) in `exists_fixedPt_add_of_isBounded_burtonKirk`: on $\mathbb{R}$ with
$A(x) = x$ (`LipschitzWith 1`) and $B(x) = 1$, the Burton--Kirk set is empty (hence bounded), yet
no $w \in \mathbb{R}$ solves $w = A(w) + B(w)$. -/
theorem not_burtonKirk_of_nonexpansive :
    LipschitzWith 1 (fun x : ℝ ↦ x) ∧
      Continuous (fun _ : ℝ ↦ (1 : ℝ)) ∧
      (∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure ((fun _ : ℝ ↦ (1 : ℝ)) '' s))) ∧
      burtonKirkSet (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)) = ∅ ∧
      Bornology.IsBounded (burtonKirkSet (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ))) ∧
      ¬ ∃ w : ℝ, w = (fun x : ℝ ↦ x) w + (fun _ : ℝ ↦ (1 : ℝ)) w := by
  have hempty : burtonKirkSet (fun x : ℝ ↦ x) (fun _ : ℝ ↦ (1 : ℝ)) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun w hw ↦ ?_
    rw [mem_burtonKirkSet_iff] at hw
    rcases hw with ⟨lam, hlam, hw⟩
    simp only [smul_eq_mul] at hw
    rw [mul_inv_cancel_left₀ hlam.1.ne', mul_one] at hw
    linarith [hlam.1]
  have hcomp : ∀ s : Set ℝ, Bornology.IsBounded s →
      IsCompact (closure ((fun _ : ℝ ↦ (1 : ℝ)) '' s)) := fun s _ ↦
    (isCompact_singleton (x := (1 : ℝ))).of_isClosed_subset isClosed_closure
      (closure_minimal (fun _ ⟨_, _, hy⟩ ↦ hy.symm) isClosed_singleton)
  refine ⟨LipschitzWith.id, continuous_const, hcomp, hempty,
    hempty ▸ Bornology.isBounded_empty, ?_⟩
  rintro ⟨w, hw⟩
  linarith

/-- Sharpness counterexample showing that boundedness of `burtonKirkSet A B` cannot be omitted
in `exists_fixedPt_add_of_isBounded_burtonKirk`: on $\mathbb{R}$ with $A(x) = 0$
(`ContractingWith 0`) and $B(x) = x + 1$, $B$ is continuous and sends bounded sets to relatively
compact sets, yet `burtonKirkSet A B` is unbounded and no $w \in \mathbb{R}$ solves
$w = A(w) + B(w)$. -/
theorem not_burtonKirk_without_boundedness :
    ContractingWith 0 (fun _ : ℝ ↦ (0 : ℝ)) ∧
      Continuous (fun x : ℝ ↦ x + 1) ∧
      (∀ s : Set ℝ, Bornology.IsBounded s → IsCompact (closure ((fun x : ℝ ↦ x + 1) '' s))) ∧
      ¬ Bornology.IsBounded (burtonKirkSet (fun _ : ℝ ↦ (0 : ℝ)) (fun x : ℝ ↦ x + 1)) ∧
      ¬ ∃ w : ℝ, w = (fun _ : ℝ ↦ (0 : ℝ)) w + (fun x : ℝ ↦ x + 1) w := by
  have hA : ContractingWith 0 (fun _ : ℝ ↦ (0 : ℝ)) := ⟨zero_lt_one, LipschitzWith.const 0⟩
  have hB_cont : Continuous (fun x : ℝ ↦ x + 1) := continuous_id.add continuous_const
  have hB_comp : ∀ s : Set ℝ, Bornology.IsBounded s →
      IsCompact (closure ((fun x : ℝ ↦ x + 1) '' s)) := by
    intro s hs
    have hK : IsCompact ((fun x : ℝ ↦ x + 1) '' closure s) := hs.isCompact_closure.image hB_cont
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_mono subset_closure) hK.isClosed)
  have hnot_bdd :
      ¬ Bornology.IsBounded (burtonKirkSet (fun _ : ℝ ↦ (0 : ℝ)) (fun x : ℝ ↦ x + 1)) := by
    intro hbdd
    obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ)
    let w : ℝ := max R 0 + 1
    let lam : ℝ := w / (w + 1)
    have hw_pos : 0 < w := by dsimp only [w]; linarith [le_max_right R 0]
    have hlam_mem : lam ∈ Set.Ioo (0 : ℝ) 1 := by
      dsimp only [lam]
      exact ⟨div_pos hw_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
    have hw_mem : w ∈ burtonKirkSet (fun _ : ℝ ↦ (0 : ℝ)) (fun x : ℝ ↦ x + 1) := by
      refine mem_burtonKirkSet_iff.mpr ⟨lam, hlam_mem, ?_⟩
      simp only [smul_eq_mul, mul_zero, zero_add]
      dsimp only [lam]
      field_simp [show w + 1 ≠ 0 by linarith]
    have hball : w ∈ Metric.closedBall (0 : ℝ) R := hR hw_mem
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hw_pos] at hball
    dsimp only [w] at hball
    linarith [le_max_left R 0]
  refine ⟨hA, hB_cont, hB_comp, hnot_bdd, ?_⟩
  rintro ⟨w, hw⟩
  linarith

end BurtonKirkWitnesses
