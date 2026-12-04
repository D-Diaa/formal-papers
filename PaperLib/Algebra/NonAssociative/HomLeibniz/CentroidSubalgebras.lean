module

public import PaperLib.Algebra.NonAssociative.HomLeibniz.Centroid
public import PaperLib.Algebra.NonAssociative.HomLeibniz.Superalgebra
public import PaperLib.Algebra.NonAssociative.HomLeibniz.Derivations
public import PaperLib.Algebra.Lie.HomLieSuperalgebra.Substructure

/-!
# Commutator Identities, Subsuperalgebras, and Bridges for Graded Derivations and Centroids

Supercommutator and composition identities between graded `α^k`-derivations and `α^k`-centroids,
unconditional Lie superalgebra and multiplicative Hom-Lie superalgebra structures inside the twist
commutant, purely even bridges to ungraded `LeftHomLeibnizAlgebra` derivations and centroids, and
characteristic-free and non-identity twist examples.

## Main declarations

All declarations below live in `Superalgebra.LeftHomLeibnizSuperalgebra`:

- `comp_mem_alphaPowHomogDerivationSubmodule`,
  `comp_mem_alphaPowHomogCentroidSubmodule_iff`,
  `comp_mem_alphaPowHomogDerivationSubmodule_iff`, and
  `bracket_mem_alphaPowHomogCentroidSubmodule_of_centroid_derivation`:
  graded derivation-centroid composition and supercommutator identities.
- `derivationLieSuperalgebra`, `centroidLieSuperalgebra`, `bracket_adK_adK`,
  `twistCommutantLeftMul_adK`, `innerDerivationLieSuperalgebra`,
  `innerDerivationHomLieSuperalgebra`, `derivationHomLieSuperalgebra`,
  `centroidHomLieSuperalgebra`: Lie and Hom-Lie subsuperalgebras in the twist commutant.
- `isGenAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_zero_iff`,
  `isAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_zero_iff`,
  `isAlphaPowHomogCentroid_ofLeftHomLeibnizAlgebra_zero_iff`,
  `isAlphaPowHomogCentralDerivation_ofLeftHomLeibnizAlgebra_zero_iff`:
  purely even bridges to ungraded `LeftHomLeibnizAlgebra` derivations and centroids.
- `heisenbergOdd_nonvacuity`, `affineSuperHomLie_nonvacuity`:
  characteristic-free and non-identity twist examples.
-/

public section

universe u v

namespace Superalgebra.LeftHomLeibnizSuperalgebra

open _root_.PaperLib.Superalgebra (HomLieSuperalgebra)

/-! ### 1. Private Graded Helpers -/

private lemma map_units_smul {R M N : Type*} [Semiring R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (u : ℤˣ) (x : M) : f (u • x) = u • f x := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma units_smul_mem_submodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S : Submodule R M} (u : ℤˣ) {x : M} (hx : x ∈ S) : u • x ∈ S := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> [simpa; simpa using S.neg_mem hx]

private lemma submodule_ne_bot_of_mem_ne_zero {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {S : Submodule R M} {x : M} (hx : x ∈ S) (hne : x ≠ 0) : S ≠ ⊥ :=
  fun h ↦ hne (by simpa [h] using hx)

private lemma mem_sup_two {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {S : ZMod 2 → Submodule R M} {d : ZMod 2} {x : M} (hx : x ∈ S d) : x ∈ S 0 ⊔ S 1 := by
  rcases eq_zero_or_eq_one d with rfl | rfl <;>
    [exact Submodule.mem_sup_left hx; exact Submodule.mem_sup_right hx]

section Helpers

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

private lemma bracket_units_smul_left (H : LeftHomLeibnizSuperalgebra R ℒ) (u : ℤˣ) (x y : L) :
    H.bracket (u • x) y = u • H.bracket x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma bracket_units_smul_right (H : LeftHomLeibnizSuperalgebra R ℒ) (u : ℤˣ) (x y : L) :
    H.bracket x (u • y) = u • H.bracket x y := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma twistPow_mem_grading (H : LeftHomLeibnizSuperalgebra R ℒ) :
    ∀ (k : ℕ) {i : ZMod 2} {x : L}, x ∈ ℒ i → H.twistPow k x ∈ ℒ i
  | 0, _, _, hx => by simpa using hx
  | k + 1, _, _, hx => by
      rw [HomModule.twistPow_succ_apply]; exact H.twist_mem_grading (twistPow_mem_grading H k hx)

private lemma linearMap_comm_twistPow {H : LeftHomLeibnizSuperalgebra R ℒ} {D : L →ₗ[R] L}
    (hcomm : D.comp H.twist = H.twist.comp D) :
    ∀ (k : ℕ) (x : L), D (H.twistPow k x) = H.twistPow k (D x)
  | 0, _ => by simp
  | k + 1, x => by rw [HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply,
      ← LinearMap.comp_apply (f := D), hcomm, LinearMap.comp_apply,
      linearMap_comm_twistPow hcomm k x]

private lemma twistPow_fix_of_fix (H : LeftHomLeibnizSuperalgebra R ℒ) {a : L}
    (htw : H.twist a = a) : ∀ k : ℕ, H.twistPow k a = a
  | 0 => rfl
  | k + 1 => by rw [HomModule.twistPow_succ_apply, twistPow_fix_of_fix H htw k, htw]

private lemma koszulSign_three_swap (i j p : ZMod 2) :
    koszulSign j i * koszulSign j p = koszulSign j (p + i) := by revert i j p; decide

end Helpers

/-! ### 2. Composition and Supercommutator Identities -/

section CommutatorAndSubalgebras

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]
variable {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ]

/-- For `D ∈ Der_{α^k}(H)_i` and `Φ ∈ Γ_{α^l}(H)_j`, `Φ ∘ D ∈ Der_{α^{k+l}}(H)_{j+i}`. -/
theorem comp_mem_alphaPowHomogDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    {k l : ℕ} {i j : ZMod 2} {D Φ : ↥(twistCommutantSubmodule H.twist)}
    (hD : D ∈ H.alphaPowHomogDerivationSubmodule k i)
    (hΦ : Φ ∈ H.alphaPowHomogCentroidSubmodule l j) :
    twistCommutantComp Φ D ∈ H.alphaPowHomogDerivationSubmodule (k + l) (j + i) := by
  rw [mem_alphaPowHomogDerivationSubmodule_iff, isAlphaPowHomogDerivation_iff] at hD ⊢
  rw [mem_alphaPowHomogCentroidSubmodule_iff, isAlphaPowHomogCentroid_iff] at hΦ
  refine ⟨mem_twistCommutantSubmodule_iff.mp (twistCommutantComp Φ D).2,
    coe_twistCommutantComp Φ D ▸ add_comm j i ▸ hΦ.2.1.comp hD.2.1, fun p x y hx ↦ ?_⟩
  simp only [coe_twistCommutantComp, LinearMap.comp_apply]
  rw [hD.2.2 p x y hx, map_add, map_units_smul, (hΦ.2.2 (p + i) _ _ (hD.2.1.map_mem hx)).1,
    (hΦ.2.2 p _ _ (twistPow_mem_grading H k hx)).2, smul_smul, ← koszulSign_add_left,
    add_comm i j, ← HomModule.twistPow_add_apply, ← HomModule.twistPow_add_apply, add_comm l k]

/-- For `D ∈ Der_{α^k}(H)_i` and `Φ ∈ Γ_{α^l}(H)_j`, `[Φ, D]' ∈ Γ_{α^{k+l}}(H)_{j+i}`. -/
theorem bracket_mem_alphaPowHomogCentroidSubmodule_of_centroid_derivation
    (H : LeftHomLeibnizSuperalgebra R ℒ) {k l : ℕ} {i j : ZMod 2}
    {D Φ : ↥(twistCommutantSubmodule H.twist)} (hD : D ∈ H.alphaPowHomogDerivationSubmodule k i)
    (hΦ : Φ ∈ H.alphaPowHomogCentroidSubmodule l j) :
    (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket Φ D ∈
      H.alphaPowHomogCentroidSubmodule (k + l) (j + i) := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  have hDg := H.alphaPowHomogDerivationSubmodule_le_grading k i hD
  have hΦg := H.alphaPowHomogCentroidSubmodule_le_grading l j hΦ
  rw [mem_alphaPowHomogCentroidSubmodule_iff, isAlphaPowHomogCentroid_iff] at hΦ ⊢
  rw [mem_alphaPowHomogDerivationSubmodule_iff, isAlphaPowHomogDerivation_iff] at hD
  let br := (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket Φ D
  refine ⟨mem_twistCommutantSubmodule_iff.mp br.2, mem_twistCommutantGrading_iff.mp
    ((twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket_mem_grading hΦg hDg),
    fun p x y hx ↦ ?_⟩
  have hbr := twistCommutantLieSuperalgebra_bracket_apply_of_mem ℒ H.isHomogeneous_twist hΦg hDg
  have hxk := twistPow_mem_grading H k hx
  refine ⟨?_, ?_⟩
  · change (br : L →ₗ[R] L) (H.bracket x y) =
      H.bracket ((br : L →ₗ[R] L) x) (H.twistPow (k + l) y)
    rw [hbr, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, hD.2.2 p x y hx, map_add, map_units_smul,
      (hΦ.2.2 (p + i) _ _ (hD.2.1.map_mem hx)).1, (hΦ.2.2 p _ _ hxk).2, smul_smul,
      ← koszulSign_add_left, add_comm i j, ← HomModule.twistPow_add_apply,
      ← HomModule.twistPow_add_apply, add_comm l k, (hΦ.2.2 p x y hx).1,
      hD.2.2 (p + j) _ _ (hΦ.2.1.map_mem hx), ← HomModule.twistPow_add_apply,
      ← linearMap_comm_twistPow hΦ.1 k x, linearMap_comm_twistPow hD.1 l y,
      ← (hΦ.2.2 p _ _ hxk).1, (hΦ.2.2 p _ _ hxk).2, ← HomModule.twistPow_add_apply, add_comm l k]
    simp only [smul_add, smul_smul, (by decide : ∀ i j p : ZMod 2,
      koszulSign j i * (koszulSign i (p + j) * koszulSign j p) = koszulSign (j + i) p) i j p,
      add_sub_add_right_eq_sub, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      map_sub, H.bracket_units_smul_left]
  · change (br : L →ₗ[R] L) (H.bracket x y) =
      koszulSign (j + i) p • H.bracket (H.twistPow (k + l) x) ((br : L →ₗ[R] L) y)
    rw [hbr, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, hD.2.2 p x y hx, map_add, map_units_smul,
      (hΦ.2.2 (p + i) _ _ (hD.2.1.map_mem hx)).2, (hΦ.2.2 p _ _ hxk).2, smul_smul,
      ← koszulSign_add_left, add_comm i j, ← HomModule.twistPow_add_apply, add_comm l k,
      (hΦ.2.2 p x y hx).2, map_units_smul, hD.2.2 p _ _ (twistPow_mem_grading H l hx),
      ← HomModule.twistPow_add_apply, linearMap_comm_twistPow hD.1 l x,
      linearMap_comm_twistPow hΦ.1 k y]
    simp only [smul_add, smul_smul, (by decide : ∀ i j p : ZMod 2, koszulSign j i *
      (koszulSign j p * koszulSign i p) = koszulSign (j + i) p * koszulSign j i) i j p,
      koszulSign_three_swap]
    rw [add_sub_add_left_eq_sub, ← smul_smul, ← smul_sub]
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub,
      H.bracket_units_smul_right]

/-- `D ∘ Φ ∈ Γ_{α^{k+l}}(H)_{i+j}` iff `Φ ∘ D ∈ ZDer_{α^{k+l}}(H)_{j+i}`. -/
theorem comp_mem_alphaPowHomogCentroidSubmodule_iff (H : LeftHomLeibnizSuperalgebra R ℒ)
    {k l : ℕ} {i j : ZMod 2} {D Φ : ↥(twistCommutantSubmodule H.twist)}
    (hD : D ∈ H.alphaPowHomogDerivationSubmodule k i)
    (hΦ : Φ ∈ H.alphaPowHomogCentroidSubmodule l j) :
    twistCommutantComp D Φ ∈ H.alphaPowHomogCentroidSubmodule (k + l) (i + j) ↔
      twistCommutantComp Φ D ∈ H.alphaPowHomogCentralDerivationSubmodule (k + l) (j + i) := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  have hbr : twistCommutantComp Φ D - koszulSign j i • twistCommutantComp D Φ ∈
      H.alphaPowHomogCentroidSubmodule (k + l) (j + i) :=
    twistCommutantLieSuperalgebra_bracket_eq_of_mem ℒ H.isHomogeneous_twist
      (H.alphaPowHomogCentroidSubmodule_le_grading l j hΦ)
      (H.alphaPowHomogDerivationSubmodule_le_grading k i hD) ▸
      H.bracket_mem_alphaPowHomogCentroidSubmodule_of_centroid_derivation hD hΦ
  rw [H.alphaPowHomogCentralDerivationSubmodule_eq_inf (k + l) (j + i), Submodule.mem_inf,
    and_iff_right (H.comp_mem_alphaPowHomogDerivationSubmodule hD hΦ), add_comm i j]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h1 := (H.alphaPowHomogCentroidSubmodule (k + l) (j + i)).add_mem hbr
      (units_smul_mem_submodule (koszulSign j i) h)
    rwa [sub_add_cancel] at h1
  · have h1 := units_smul_mem_submodule (koszulSign j i)
      ((H.alphaPowHomogCentroidSubmodule (k + l) (j + i)).sub_mem h hbr)
    rwa [sub_sub_cancel, smul_smul, koszulSign_mul_self, one_smul] at h1

/-- `D ∘ Φ ∈ Der_{α^{k+l}}(H)_{i+j}` iff `[D, Φ]' ∈ ZDer_{α^{k+l}}(H)_{i+j}`. -/
theorem comp_mem_alphaPowHomogDerivationSubmodule_iff (H : LeftHomLeibnizSuperalgebra R ℒ)
    {k l : ℕ} {i j : ZMod 2} {D Φ : ↥(twistCommutantSubmodule H.twist)}
    (hD : D ∈ H.alphaPowHomogDerivationSubmodule k i)
    (hΦ : Φ ∈ H.alphaPowHomogCentroidSubmodule l j) :
    twistCommutantComp D Φ ∈ H.alphaPowHomogDerivationSubmodule (k + l) (i + j) ↔
      (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket D Φ ∈
        H.alphaPowHomogCentralDerivationSubmodule (k + l) (i + j) := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  have hDg := H.alphaPowHomogDerivationSubmodule_le_grading k i hD
  have hΦg := H.alphaPowHomogCentroidSubmodule_le_grading l j hΦ
  have hbr_cent : (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket D Φ ∈
      H.alphaPowHomogCentroidSubmodule (k + l) (i + j) := by
    rw [(twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket_skew hDg hΦg,
      add_comm i j]
    exact (H.alphaPowHomogCentroidSubmodule (k + l) (j + i)).neg_mem (units_smul_mem_submodule
      (koszulSign i j)
      (H.bracket_mem_alphaPowHomogCentroidSubmodule_of_centroid_derivation hD hΦ))
  have hΦD : twistCommutantComp Φ D ∈ H.alphaPowHomogDerivationSubmodule (k + l) (i + j) :=
    add_comm i j ▸ H.comp_mem_alphaPowHomogDerivationSubmodule hD hΦ
  rw [H.alphaPowHomogCentralDerivationSubmodule_eq_inf (k + l) (i + j), Submodule.mem_inf,
    and_iff_left hbr_cent, twistCommutantLieSuperalgebra_bracket_eq_of_mem ℒ _ hDg hΦg]
  refine ⟨fun h ↦ (H.alphaPowHomogDerivationSubmodule (k + l) (i + j)).sub_mem h
      (units_smul_mem_submodule (koszulSign i j) hΦD), fun h ↦ ?_⟩
  have h1 := (H.alphaPowHomogDerivationSubmodule (k + l) (i + j)).add_mem h
    (units_smul_mem_submodule (koszulSign i j) hΦD)
  rwa [sub_add_cancel] at h1

/-! ### 3. Lie and Hom-Lie Subsuperalgebra Structures -/

/-- Homogeneous `α^k`-derivations are closed under the commutant superbracket unconditionally. -/
theorem bracket_mem_alphaPowHomogDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    {k l : ℕ} {i j : ZMod 2} {D₁ D₂ : ↥(twistCommutantSubmodule H.twist)}
    (hD₁ : D₁ ∈ H.alphaPowHomogDerivationSubmodule k i)
    (hD₂ : D₂ ∈ H.alphaPowHomogDerivationSubmodule l j) :
    (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket D₁ D₂ ∈
      H.alphaPowHomogDerivationSubmodule (k + l) (i + j) := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  have hD₁g := H.alphaPowHomogDerivationSubmodule_le_grading k i hD₁
  have hD₂g := H.alphaPowHomogDerivationSubmodule_le_grading l j hD₂
  rw [mem_alphaPowHomogDerivationSubmodule_iff, isAlphaPowHomogDerivation_iff] at hD₁ hD₂ ⊢
  let br := (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket D₁ D₂
  refine ⟨mem_twistCommutantSubmodule_iff.mp br.2, mem_twistCommutantGrading_iff.mp
    ((twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket_mem_grading hD₁g hD₂g),
    fun p x y hx ↦ ?_⟩
  have hbr := twistCommutantLieSuperalgebra_bracket_apply_of_mem ℒ H.isHomogeneous_twist hD₁g hD₂g
  have hcomm₁ := linearMap_comm_twistPow hD₁.1; have hcomm₂ := linearMap_comm_twistPow hD₂.1
  have hsmc (a b c : ZMod 2) : koszulSign b c * koszulSign a c = koszulSign (a + b) c := by
    rw [← koszulSign_add_left, add_comm b a]
  change (br : L →ₗ[R] L) (H.bracket x y) = H.bracket ((br : L →ₗ[R] L) x) (H.twistPow (k + l) y)
    + koszulSign (i + j) p • H.bracket (H.twistPow (k + l) x) ((br : L →ₗ[R] L) y)
  rw [hbr, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    hD₂.2.2 p x y hx, map_add, map_units_smul, hD₁.2.2 (p + j) _ _ (hD₂.2.1.map_mem hx),
    hD₁.2.2 p _ _ (twistPow_mem_grading H l hx), hcomm₁ l x, hcomm₁ l y, hD₁.2.2 p x y hx,
    map_add, map_units_smul, hD₂.2.2 (p + i) _ _ (hD₁.2.1.map_mem hx),
    hD₂.2.2 p _ _ (twistPow_mem_grading H k hx), hcomm₂ k y, hcomm₂ k x]
  simp only [← HomModule.twistPow_add_apply]; rw [congrArg H.twistPow (add_comm l k)]
  simp only [smul_add, smul_smul, hsmc, (by decide : ∀ i j p : ZMod 2,
    koszulSign i j * koszulSign j (p + i) = koszulSign j p) i j p, koszulSign_three_swap j i p,
    LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, map_sub,
    H.bracket_units_smul_left, H.bracket_units_smul_right, smul_sub]
  rw [mul_comm (koszulSign i j) (koszulSign (j + i) p)]; abel_nf

/-- Homogeneous `α^k`-centroid elements are closed under `twistCommutantComp`. -/
theorem comp_mem_alphaPowHomogCentroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    {k l : ℕ} {i j : ZMod 2} {Φ₁ Φ₂ : ↥(twistCommutantSubmodule H.twist)}
    (hΦ₁ : Φ₁ ∈ H.alphaPowHomogCentroidSubmodule k i)
    (hΦ₂ : Φ₂ ∈ H.alphaPowHomogCentroidSubmodule l j) :
    twistCommutantComp Φ₁ Φ₂ ∈ H.alphaPowHomogCentroidSubmodule (k + l) (i + j) := by
  rw [mem_alphaPowHomogCentroidSubmodule_iff, isAlphaPowHomogCentroid_iff] at hΦ₁ hΦ₂ ⊢
  refine ⟨mem_twistCommutantSubmodule_iff.mp (twistCommutantComp Φ₁ Φ₂).2,
    coe_twistCommutantComp Φ₁ Φ₂ ▸ add_comm i j ▸ hΦ₁.2.1.comp hΦ₂.2.1, fun p x y hx ↦ ?_⟩
  simp only [coe_twistCommutantComp, LinearMap.comp_apply]
  exact ⟨by rw [(hΦ₂.2.2 p x y hx).1, (hΦ₁.2.2 (p + j) _ _ (hΦ₂.2.1.map_mem hx)).1,
      ← HomModule.twistPow_add_apply, add_comm k l],
    by rw [(hΦ₂.2.2 p x y hx).2, map_units_smul, (hΦ₁.2.2 p _ _ (twistPow_mem_grading H l hx)).2,
      smul_smul, ← koszulSign_add_left, add_comm j i, ← HomModule.twistPow_add_apply,
      add_comm k l]⟩

/-- The supercommutator of two homogeneous centroid elements is a homogeneous central derivation.
-/
theorem bracket_mem_alphaPowHomogCentralDerivationSubmodule_of_centroid
    (H : LeftHomLeibnizSuperalgebra R ℒ) {k l : ℕ} {i j : ZMod 2}
    {Φ₁ Φ₂ : ↥(twistCommutantSubmodule H.twist)} (hΦ₁ : Φ₁ ∈ H.alphaPowHomogCentroidSubmodule k i)
    (hΦ₂ : Φ₂ ∈ H.alphaPowHomogCentroidSubmodule l j) :
    (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket Φ₁ Φ₂ ∈
      H.alphaPowHomogCentralDerivationSubmodule (k + l) (i + j) := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let brΩ := (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket
  have hΦ₁g := H.alphaPowHomogCentroidSubmodule_le_grading k i hΦ₁
  have hΦ₂g := H.alphaPowHomogCentroidSubmodule_le_grading l j hΦ₂
  have hbr_cent : brΩ Φ₁ Φ₂ ∈ H.alphaPowHomogCentroidSubmodule (k + l) (i + j) :=
    twistCommutantLieSuperalgebra_bracket_eq_of_mem ℒ H.isHomogeneous_twist hΦ₁g hΦ₂g ▸
      (H.alphaPowHomogCentroidSubmodule (k + l) (i + j)).sub_mem
        (H.comp_mem_alphaPowHomogCentroidSubmodule hΦ₁ hΦ₂) (units_smul_mem_submodule
          (koszulSign i j) (add_comm i j ▸ add_comm k l ▸
            H.comp_mem_alphaPowHomogCentroidSubmodule hΦ₂ hΦ₁))
  rw [mem_alphaPowHomogCentroidSubmodule_iff, isAlphaPowHomogCentroid_iff] at hΦ₁ hΦ₂ hbr_cent
  rw [mem_alphaPowHomogCentralDerivationSubmodule_iff, isAlphaPowHomogCentralDerivation_iff]
  refine ⟨hbr_cent.1, hbr_cent.2.1, fun p x y hx ↦ ?_⟩
  have h0 : (brΩ Φ₁ Φ₂ : L →ₗ[R] L) (H.bracket x y) = 0 := by
    have hxk := twistPow_mem_grading H k hx
    rw [twistCommutantLieSuperalgebra_bracket_apply_of_mem ℒ H.isHomogeneous_twist hΦ₁g hΦ₂g,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      (hΦ₂.2.2 p x y hx).1, (hΦ₁.2.2 (p + j) _ _ (hΦ₂.2.1.map_mem hx)).2,
      ← linearMap_comm_twistPow hΦ₂.1 k x, linearMap_comm_twistPow hΦ₁.1 l y,
      ← (hΦ₂.2.2 p _ _ hxk).1, (hΦ₂.2.2 p _ _ hxk).2, (hΦ₁.2.2 p x y hx).2,
      map_units_smul (Φ₂ : L →ₗ[R] L), (hΦ₂.2.2 p _ _ hxk).2]
    simp only [smul_smul]; rw [(by decide : ∀ i j p : ZMod 2, koszulSign i (p + j) * koszulSign j p
      = koszulSign i j * (koszulSign i p * koszulSign j p)) i j p, sub_self]
  have hsm := congrArg (koszulSign (i + j) p • ·) (show koszulSign (i + j) p •
      H.bracket (H.twistPow (k + l) x) ((brΩ Φ₁ Φ₂ : L →ₗ[R] L) y) = 0 by
    rw [← (hbr_cent.2.2 p x y hx).2, h0])
  rw [smul_smul, koszulSign_mul_self, one_smul, smul_zero] at hsm
  exact ⟨h0, by rw [← (hbr_cent.2.2 p x y hx).1, h0], hsm⟩

/-- Homogeneous `α^k`-centroid elements are closed under the commutant superbracket
unconditionally. -/
theorem bracket_mem_alphaPowHomogCentroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    {k l : ℕ} {i j : ZMod 2} {Φ₁ Φ₂ : ↥(twistCommutantSubmodule H.twist)}
    (hΦ₁ : Φ₁ ∈ H.alphaPowHomogCentroidSubmodule k i)
    (hΦ₂ : Φ₂ ∈ H.alphaPowHomogCentroidSubmodule l j) :
    (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket Φ₁ Φ₂ ∈
      H.alphaPowHomogCentroidSubmodule (k + l) (i + j) :=
  (H.alphaPowHomogCentralDerivationSubmodule_eq_inf (k + l) (i + j) ▸
    H.bracket_mem_alphaPowHomogCentralDerivationSubmodule_of_centroid hΦ₁ hΦ₂).2

private lemma bracket_mem_iSup_sup_of_mem (H : LeftHomLeibnizSuperalgebra R ℒ)
    (P : ℕ → ZMod 2 → Submodule R ↥(twistCommutantSubmodule H.twist))
    (hbr : ∀ ⦃k l : ℕ⦄ ⦃i j : ZMod 2⦄ ⦃u v : ↥(twistCommutantSubmodule H.twist)⦄, u ∈ P k i →
      v ∈ P l j → (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket u v ∈
        P (k + l) (i + j))
    {u v : ↥(twistCommutantSubmodule H.twist)}
    (hu : u ∈ ⨆ k : ℕ, (P k 0 ⊔ P k 1)) (hv : v ∈ ⨆ k : ℕ, (P k 0 ⊔ P k 1)) :
    (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket u v ∈
      ⨆ k : ℕ, (P k 0 ⊔ P k 1) := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let brΩ := (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket
  let S : Submodule R ↥(twistCommutantSubmodule H.twist) := ⨆ k : ℕ, (P k 0 ⊔ P k 1)
  have hg {k : ℕ} {i : ZMod 2} {w : ↥(twistCommutantSubmodule H.twist)} (hw : w ∈ P k i) :
      brΩ u w ∈ S := (iSup_le fun m ↦ sup_le
    (fun _ ha ↦ Submodule.mem_iSup_of_mem (m + k) (mem_sup_two (hbr ha hw)))
    (fun _ ha ↦ Submodule.mem_iSup_of_mem (m + k) (mem_sup_two (hbr ha hw))) :
      S ≤ S.comap (brΩ.flip w)) hu
  exact (iSup_le fun _ ↦ sup_le (fun _ hw ↦ hg hw) (fun _ hw ↦ hg hw) : S ≤ S.comap (brΩ u)) hv

theorem bracket_mem_derivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    {D₁ D₂ : ↥(twistCommutantSubmodule H.twist)} (hD₁ : D₁ ∈ H.derivationSubmodule)
    (hD₂ : D₂ ∈ H.derivationSubmodule) : (twistCommutantLieSuperalgebra ℒ
      H.isHomogeneous_twist).bracket D₁ D₂ ∈ H.derivationSubmodule := by
  simp_rw [H.derivationSubmodule_def, H.alphaPowDerivationSubmodule_def] at hD₁ hD₂ ⊢
  exact H.bracket_mem_iSup_sup_of_mem H.alphaPowHomogDerivationSubmodule
    (fun _ _ _ _ _ _ h₁ h₂ ↦ H.bracket_mem_alphaPowHomogDerivationSubmodule h₁ h₂) hD₁ hD₂

theorem bracket_mem_centroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    {Φ₁ Φ₂ : ↥(twistCommutantSubmodule H.twist)} (hΦ₁ : Φ₁ ∈ H.centroidSubmodule)
    (hΦ₂ : Φ₂ ∈ H.centroidSubmodule) : (twistCommutantLieSuperalgebra ℒ
      H.isHomogeneous_twist).bracket Φ₁ Φ₂ ∈ H.centroidSubmodule := by
  simp_rw [H.centroidSubmodule_def, H.alphaPowCentroidSubmodule_def] at hΦ₁ hΦ₂ ⊢
  exact H.bracket_mem_iSup_sup_of_mem H.alphaPowHomogCentroidSubmodule
    (fun _ _ _ _ _ _ h₁ h₂ ↦ H.bracket_mem_alphaPowHomogCentroidSubmodule h₁ h₂) hΦ₁ hΦ₂

/-- The Lie superalgebra structure on `Der(H)`, unconditionally. -/
@[expose, instance_reducible] def derivationLieSuperalgebra
    (H : LeftHomLeibnizSuperalgebra R ℒ) :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    let _ := decompositionSubGrading (twistCommutantGrading ℒ H.twist)
      H.isGradedSubmodule_derivationSubmodule
    LieSuperalgebra R (L := ↥H.derivationSubmodule)
      (subGrading (twistCommutantGrading ℒ H.twist) H.derivationSubmodule) :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let _ := twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist
  LieSuperalgebra.subalgebra _ H.isGradedSubmodule_derivationSubmodule
    fun _ h₁ _ h₂ ↦ H.bracket_mem_derivationSubmodule h₁ h₂

@[simp, grind =] theorem coe_derivationLieSuperalgebra_bracket
    (H : LeftHomLeibnizSuperalgebra R ℒ) (u v : ↥H.derivationSubmodule) :
    ((H.derivationLieSuperalgebra.bracket u v : ↥H.derivationSubmodule) :
        ↥(twistCommutantSubmodule H.twist)) =
      (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket u v := rfl

/-- The Lie superalgebra structure on `Γ(H)`, unconditionally. -/
@[expose, instance_reducible] def centroidLieSuperalgebra (H : LeftHomLeibnizSuperalgebra R ℒ) :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    let _ := decompositionSubGrading (twistCommutantGrading ℒ H.twist)
      H.isGradedSubmodule_centroidSubmodule
    LieSuperalgebra R (L := ↥H.centroidSubmodule)
      (subGrading (twistCommutantGrading ℒ H.twist) H.centroidSubmodule) :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let _ := twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist
  LieSuperalgebra.subalgebra _ H.isGradedSubmodule_centroidSubmodule
    fun _ h₁ _ h₂ ↦ H.bracket_mem_centroidSubmodule h₁ h₂

@[simp, grind =] theorem coe_centroidLieSuperalgebra_bracket (H : LeftHomLeibnizSuperalgebra R ℒ)
    (u v : ↥H.centroidSubmodule) :
    ((H.centroidLieSuperalgebra.bracket u v : ↥H.centroidSubmodule) :
        ↥(twistCommutantSubmodule H.twist)) =
      (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket u v := rfl

/-- Bracket identity for inner derivations: `[ad_k(a), ad_l(b)]' = ad_{k+l+1}([a, b])`. -/
theorem bracket_adK_adK (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative]
    (k l : ℕ) {i j : ZMod 2} {a b : L} (ha : a ∈ ℒ i) (hb : b ∈ ℒ j)
    (ha_tw : H.twist a = a) (hb_tw : H.twist b = b) :
    (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket
        ⟨H.adK k a, H.adK_mem_twistCommutantSubmodule k ha_tw⟩
        ⟨H.adK l b, H.adK_mem_twistCommutantSubmodule l hb_tw⟩ =
      ⟨H.adK (k + l + 1) (H.bracket a b), H.adK_mem_twistCommutantSubmodule (k + l + 1)
          (by rw [IsMultiplicative.map_bracket, ha_tw, hb_tw])⟩ := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  apply Subtype.ext; rw [twistCommutantLieSuperalgebra_bracket_apply_of_mem _ _
    (mem_twistCommutantGrading_iff.mpr (H.isHomogeneous_adK k ha))
    (mem_twistCommutantGrading_iff.mpr (H.isHomogeneous_adK l hb))]
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, adK_apply,
    IsMultiplicative.map_twistPow_bracket, H.twistPow_fix_of_fix ha_tw,
    H.twistPow_fix_of_fix hb_tw, ← HomModule.twistPow_add_apply, add_comm l k]
  conv_lhs => arg 1; arg 1; rw [← ha_tw]
  conv_lhs => arg 2; arg 2; arg 1; rw [← hb_tw]
  rw [H.left_leibniz (H.twistPow (k + l) x) ha hb, HomModule.twistPow_succ_apply]; abel

/-- Left multiplication by `H.twist` sends `ad_k(a)` to `ad_{k+1}(a)` when `H.twist a = a`. -/
theorem twistCommutantLeftMul_adK (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative]
    (k : ℕ) {a : L} (htw : H.twist a = a) :
    twistCommutantLeftMul H.twist ⟨H.adK k a, H.adK_mem_twistCommutantSubmodule k htw⟩ =
      ⟨H.adK (k + 1) a, H.adK_mem_twistCommutantSubmodule (k + 1) htw⟩ :=
  Subtype.ext <| LinearMap.ext fun x ↦ by simp only [coe_twistCommutantLeftMul_apply,
    LinearMap.comp_apply, adK_apply, IsMultiplicative.map_bracket, htw,
    HomModule.twistPow_succ_apply]

theorem twistCommutantLeftMul_mem_alphaPowHomogDerivationSubmodule
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] {k : ℕ} {d : ZMod 2}
    {D : ↥(twistCommutantSubmodule H.twist)} (hD : D ∈ H.alphaPowHomogDerivationSubmodule k d) :
    twistCommutantLeftMul H.twist D ∈ H.alphaPowHomogDerivationSubmodule (k + 1) d := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  have hdeg := twistCommutantLeftMul_mem_grading ℒ H.isHomogeneous_twist
    (H.alphaPowHomogDerivationSubmodule_le_grading k d hD)
  rw [mem_alphaPowHomogDerivationSubmodule_iff, isAlphaPowHomogDerivation_iff] at hD ⊢
  refine ⟨mem_twistCommutantSubmodule_iff.mp (twistCommutantLeftMul H.twist D).2,
    mem_twistCommutantGrading_iff.mp hdeg, fun i x y hx ↦ ?_⟩
  rw [coe_twistCommutantLeftMul_apply, LinearMap.comp_apply, hD.2.2 i x y hx, map_add,
    map_units_smul, IsMultiplicative.map_bracket, IsMultiplicative.map_bracket,
    HomModule.twistPow_succ_apply, HomModule.twistPow_succ_apply]; rfl

theorem twistCommutantLeftMul_mem_alphaPowHomogCentroidSubmodule
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] {k : ℕ} {d : ZMod 2}
    {Φ : ↥(twistCommutantSubmodule H.twist)} (hΦ : Φ ∈ H.alphaPowHomogCentroidSubmodule k d) :
    twistCommutantLeftMul H.twist Φ ∈ H.alphaPowHomogCentroidSubmodule (k + 1) d := by
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  have hdeg := twistCommutantLeftMul_mem_grading ℒ H.isHomogeneous_twist
    (H.alphaPowHomogCentroidSubmodule_le_grading k d hΦ)
  rw [mem_alphaPowHomogCentroidSubmodule_iff, isAlphaPowHomogCentroid_iff] at hΦ ⊢
  refine ⟨mem_twistCommutantSubmodule_iff.mp (twistCommutantLeftMul H.twist Φ).2,
    mem_twistCommutantGrading_iff.mp hdeg, fun i x y hx ↦ ?_⟩
  rw [coe_twistCommutantLeftMul_apply, LinearMap.comp_apply]
  exact ⟨by rw [(hΦ.2.2 i x y hx).1, IsMultiplicative.map_bracket,
      HomModule.twistPow_succ_apply]; rfl,
    by rw [(hΦ.2.2 i x y hx).2, map_units_smul, IsMultiplicative.map_bracket,
      HomModule.twistPow_succ_apply]; rfl⟩

private lemma twistCommutantLeftMul_mem_iSup_sup (H : LeftHomLeibnizSuperalgebra R ℒ)
    (P : ℕ → ZMod 2 → Submodule R ↥(twistCommutantSubmodule H.twist))
    (hmul : ∀ ⦃k : ℕ⦄ ⦃i : ZMod 2⦄ ⦃u : ↥(twistCommutantSubmodule H.twist)⦄,
      u ∈ P k i → twistCommutantLeftMul H.twist u ∈ P (k + 1) i)
    {u : ↥(twistCommutantSubmodule H.twist)} (hu : u ∈ ⨆ k : ℕ, (P k 0 ⊔ P k 1)) :
    twistCommutantLeftMul H.twist u ∈ ⨆ k : ℕ, (P k 0 ⊔ P k 1) :=
  (iSup_le fun k ↦ sup_le (fun _ hx ↦ Submodule.mem_iSup_of_mem (k + 1) (mem_sup_two (hmul hx)))
    (fun _ hx ↦ Submodule.mem_iSup_of_mem (k + 1) (mem_sup_two (hmul hx))) :
      (⨆ k : ℕ, (P k 0 ⊔ P k 1)) ≤
        (⨆ k : ℕ, (P k 0 ⊔ P k 1)).comap (twistCommutantLeftMul H.twist)) hu

theorem twistCommutantLeftMul_mem_derivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] {D : ↥(twistCommutantSubmodule H.twist)}
    (hD : D ∈ H.derivationSubmodule) :
    twistCommutantLeftMul H.twist D ∈ H.derivationSubmodule := by
  simp_rw [H.derivationSubmodule_def, H.alphaPowDerivationSubmodule_def] at hD ⊢
  exact H.twistCommutantLeftMul_mem_iSup_sup H.alphaPowHomogDerivationSubmodule
    (fun _ _ _ hu ↦ H.twistCommutantLeftMul_mem_alphaPowHomogDerivationSubmodule hu) hD

theorem twistCommutantLeftMul_mem_centroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] {Φ : ↥(twistCommutantSubmodule H.twist)}
    (hΦ : Φ ∈ H.centroidSubmodule) :
    twistCommutantLeftMul H.twist Φ ∈ H.centroidSubmodule := by
  simp_rw [H.centroidSubmodule_def, H.alphaPowCentroidSubmodule_def] at hΦ ⊢
  exact H.twistCommutantLeftMul_mem_iSup_sup H.alphaPowHomogCentroidSubmodule
    (fun _ _ _ hu ↦ H.twistCommutantLeftMul_mem_alphaPowHomogCentroidSubmodule hu) hΦ

theorem twistCommutantLeftMul_mem_innerDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] {D : ↥(twistCommutantSubmodule H.twist)}
    (hD : D ∈ H.innerDerivationSubmodule) :
    twistCommutantLeftMul H.twist D ∈ H.innerDerivationSubmodule := by
  rw [H.innerDerivationSubmodule_def] at hD
  refine Submodule.span_induction (fun u ⟨k, _, a, ha, htw, hu⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact add_mem ha hb)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hD
  have hu' : u = ⟨H.adK k a, H.adK_mem_twistCommutantSubmodule k htw⟩ := Subtype.ext hu
  rw [hu', H.twistCommutantLeftMul_adK k htw]
  exact H.adK_mem_innerDerivationSubmodule (k + 1) ha htw

theorem bracket_mem_innerDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] {D₁ D₂ : ↥(twistCommutantSubmodule H.twist)}
    (hD₁ : D₁ ∈ H.innerDerivationSubmodule) (hD₂ : D₂ ∈ H.innerDerivationSubmodule) :
    (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket D₁ D₂ ∈
      H.innerDerivationSubmodule := by
  let brΩ := (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket
  rw [H.innerDerivationSubmodule_def] at hD₁ hD₂
  refine Submodule.span_induction (fun v ⟨l, _, b, hb, hbw, hv⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hc ↦ by rw [map_add]; exact add_mem ha hc)
    (fun r _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ r ha) hD₂
  have hv' : v = ⟨H.adK l b, H.adK_mem_twistCommutantSubmodule l hbw⟩ := Subtype.ext hv
  rw [hv']
  refine Submodule.span_induction (fun u ⟨k, _, a, ha, haw, hu⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hc ↦ by rw [LinearMap.map_add]; exact add_mem ha hc)
    (fun r _ _ ha ↦ by rw [LinearMap.map_smul]; exact Submodule.smul_mem _ r ha) hD₁
  have hu' : u = ⟨H.adK k a, H.adK_mem_twistCommutantSubmodule k haw⟩ := Subtype.ext hu
  change brΩ u _ ∈ H.innerDerivationSubmodule
  rw [hu', H.bracket_adK_adK k l ha hb haw hbw]
  exact H.adK_mem_innerDerivationSubmodule (k + l + 1) (H.bracket_mem_grading ha hb)
    (by rw [IsMultiplicative.map_bracket, haw, hbw])

theorem isHomSubalgebra_innerDerivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] : let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    let _ := twistCommutantHomLieSuperalgebra ℒ H.isHomogeneous_twist
    HomLieSuperalgebra.IsHomSubalgebra (twistCommutantGrading ℒ H.twist)
      H.innerDerivationSubmodule :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let _ := twistCommutantHomLieSuperalgebra ℒ H.isHomogeneous_twist
  ⟨H.isGradedSubmodule_innerDerivationSubmodule, fun _ _ ↦ H.bracket_mem_innerDerivationSubmodule,
    fun _ ↦ H.twistCommutantLeftMul_mem_innerDerivationSubmodule⟩

theorem isHomSubalgebra_derivationSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] : let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    let _ := twistCommutantHomLieSuperalgebra ℒ H.isHomogeneous_twist
    HomLieSuperalgebra.IsHomSubalgebra (twistCommutantGrading ℒ H.twist) H.derivationSubmodule :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let _ := twistCommutantHomLieSuperalgebra ℒ H.isHomogeneous_twist
  ⟨H.isGradedSubmodule_derivationSubmodule, fun _ _ ↦ H.bracket_mem_derivationSubmodule,
    fun _ ↦ H.twistCommutantLeftMul_mem_derivationSubmodule⟩

theorem isHomSubalgebra_centroidSubmodule (H : LeftHomLeibnizSuperalgebra R ℒ)
    [H.IsMultiplicative] : let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    let _ := twistCommutantHomLieSuperalgebra ℒ H.isHomogeneous_twist
    HomLieSuperalgebra.IsHomSubalgebra (twistCommutantGrading ℒ H.twist) H.centroidSubmodule :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let _ := twistCommutantHomLieSuperalgebra ℒ H.isHomogeneous_twist
  ⟨H.isGradedSubmodule_centroidSubmodule, fun _ _ ↦ H.bracket_mem_centroidSubmodule,
    fun _ ↦ H.twistCommutantLeftMul_mem_centroidSubmodule⟩

/-- The Lie superalgebra structure on `H.innerDerivationSubmodule` when `H` is multiplicative. -/
@[expose, instance_reducible] def innerDerivationLieSuperalgebra
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    let _ := decompositionSubGrading (twistCommutantGrading ℒ H.twist)
      H.isGradedSubmodule_innerDerivationSubmodule
    LieSuperalgebra R (L := ↥H.innerDerivationSubmodule)
      (subGrading (twistCommutantGrading ℒ H.twist) H.innerDerivationSubmodule) :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let _ := twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist
  LieSuperalgebra.subalgebra _ H.isGradedSubmodule_innerDerivationSubmodule
    fun _ h₁ _ h₂ ↦ H.bracket_mem_innerDerivationSubmodule h₁ h₂

@[simp, grind =] theorem coe_innerDerivationLieSuperalgebra_bracket
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative]
    (u v : ↥H.innerDerivationSubmodule) :
    ((H.innerDerivationLieSuperalgebra.bracket u v : ↥H.innerDerivationSubmodule) :
        ↥(twistCommutantSubmodule H.twist)) =
      (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket u v := rfl

/-- The Hom-Lie superalgebra structure on `H.innerDerivationSubmodule`. -/
@[expose, instance_reducible] def innerDerivationHomLieSuperalgebra
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    let _ := decompositionSubGrading (twistCommutantGrading ℒ H.twist)
      H.isGradedSubmodule_innerDerivationSubmodule
    HomLieSuperalgebra R (L := ↥H.innerDerivationSubmodule)
      (subGrading (twistCommutantGrading ℒ H.twist) H.innerDerivationSubmodule) :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let _ := twistCommutantHomLieSuperalgebra ℒ H.isHomogeneous_twist
  HomLieSuperalgebra.subalgebra _ H.isHomSubalgebra_innerDerivationSubmodule

@[simp, grind =] theorem coe_innerDerivationHomLieSuperalgebra_bracket
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative]
    (u v : ↥H.innerDerivationSubmodule) :
    ((H.innerDerivationHomLieSuperalgebra.bracket u v : ↥H.innerDerivationSubmodule) :
        ↥(twistCommutantSubmodule H.twist)) =
      (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket u v := rfl

@[simp, grind =] theorem coe_innerDerivationHomLieSuperalgebra_twist
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] (u : ↥H.innerDerivationSubmodule) :
    ((H.innerDerivationHomLieSuperalgebra.twist u : ↥H.innerDerivationSubmodule) :
        ↥(twistCommutantSubmodule H.twist)) = twistCommutantLeftMul H.twist u := rfl

/-- The Hom-Lie superalgebra structure on `H.derivationSubmodule`. -/
@[expose, instance_reducible] def derivationHomLieSuperalgebra
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    let _ := decompositionSubGrading (twistCommutantGrading ℒ H.twist)
      H.isGradedSubmodule_derivationSubmodule
    HomLieSuperalgebra R (L := ↥H.derivationSubmodule)
      (subGrading (twistCommutantGrading ℒ H.twist) H.derivationSubmodule) :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let _ := twistCommutantHomLieSuperalgebra ℒ H.isHomogeneous_twist
  HomLieSuperalgebra.subalgebra _ H.isHomSubalgebra_derivationSubmodule

@[simp, grind =] theorem coe_derivationHomLieSuperalgebra_bracket
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] (u v : ↥H.derivationSubmodule) :
    ((H.derivationHomLieSuperalgebra.bracket u v : ↥H.derivationSubmodule) :
        ↥(twistCommutantSubmodule H.twist)) =
      (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket u v := rfl

@[simp, grind =] theorem coe_derivationHomLieSuperalgebra_twist
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] (u : ↥H.derivationSubmodule) :
    ((H.derivationHomLieSuperalgebra.twist u : ↥H.derivationSubmodule) :
        ↥(twistCommutantSubmodule H.twist)) = twistCommutantLeftMul H.twist u := rfl

/-- The Hom-Lie superalgebra structure on `H.centroidSubmodule`. -/
@[expose, instance_reducible] def centroidHomLieSuperalgebra
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] :
    let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
    let _ := decompositionSubGrading (twistCommutantGrading ℒ H.twist)
      H.isGradedSubmodule_centroidSubmodule
    HomLieSuperalgebra R (L := ↥H.centroidSubmodule)
      (subGrading (twistCommutantGrading ℒ H.twist) H.centroidSubmodule) :=
  let _ := decompositionTwistCommutantGrading ℒ H.isHomogeneous_twist
  let _ := twistCommutantHomLieSuperalgebra ℒ H.isHomogeneous_twist
  HomLieSuperalgebra.subalgebra _ H.isHomSubalgebra_centroidSubmodule

@[simp, grind =] theorem coe_centroidHomLieSuperalgebra_bracket
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] (u v : ↥H.centroidSubmodule) :
    ((H.centroidHomLieSuperalgebra.bracket u v : ↥H.centroidSubmodule) :
        ↥(twistCommutantSubmodule H.twist)) =
      (twistCommutantLieSuperalgebra ℒ H.isHomogeneous_twist).bracket u v := rfl

@[simp, grind =] theorem coe_centroidHomLieSuperalgebra_twist
    (H : LeftHomLeibnizSuperalgebra R ℒ) [H.IsMultiplicative] (u : ↥H.centroidSubmodule) :
    ((H.centroidHomLieSuperalgebra.twist u : ↥H.centroidSubmodule) :
        ↥(twistCommutantSubmodule H.twist)) = twistCommutantLeftMul H.twist u := rfl

end CommutatorAndSubalgebras

/-! ### 4. Bridges to Ungraded Hom-Leibniz Algebras and Examples -/

section PurelyEvenBridge

variable {R : Type u} [CommRing R] {L : Type v} [AddCommGroup L] [Module R L]

private lemma eq_zero_of_isHomogeneous_one_purelyEven {D : L →ₗ[R] L}
    (hD : TauCeti.LinearMap.IsHomogeneous D (purelyEvenGrading R L) (purelyEvenGrading R L) 1) :
    D = 0 := LinearMap.ext fun x ↦
  (mem_purelyEvenGrading_one_iff R L).mp <| zero_add (1 : ZMod 2) ▸
    hD.map_mem (mem_purelyEvenGrading_zero R L x)

@[simp] private lemma ofLeftHomLeibnizAlgebra_twistPow (H : LeftHomLeibnizAlgebra R L) :
    ∀ (k : ℕ) (x : L), (ofLeftHomLeibnizAlgebra H).twistPow k x = H.twistPow k x
  | 0, _ => rfl
  | k + 1, x => by simp only [HomModule.twistPow_succ_apply, ofLeftHomLeibnizAlgebra_twist,
      ofLeftHomLeibnizAlgebra_twistPow H k x]

theorem isGenAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_zero_iff
    (H : LeftHomLeibnizAlgebra R L) (lam mu gam : R) (k : ℕ) (D : L →ₗ[R] L) :
    (ofLeftHomLeibnizAlgebra H).IsGenAlphaPowHomogDerivation lam mu gam k 0 D ↔
      H.IsGenAlphaPowDerivation lam mu gam k D := by
  rw [isGenAlphaPowHomogDerivation_iff, LeftHomLeibnizAlgebra.isGenAlphaPowDerivation_iff]
  refine ⟨fun ⟨hc, _, h⟩ ↦ ⟨hc, fun x y ↦ ?_⟩, fun ⟨hc, h⟩ ↦ ⟨hc, ?_, ?_⟩⟩
  · simpa only [ofLeftHomLeibnizAlgebra_bracket, ofLeftHomLeibnizAlgebra_twistPow,
      koszulSign_zero_left, one_smul] using h 0 x y (mem_purelyEvenGrading_zero R L x)
  · refine TauCeti.LinearMap.isHomogeneous_def.mpr fun i _ hx ↦ ?_
    rcases eq_zero_or_eq_one i with rfl | rfl
    · exact mem_purelyEvenGrading_zero R L _
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hx, map_zero, add_zero]; exact zero_mem _
  · intro i x y hx; rcases eq_zero_or_eq_one i with rfl | rfl
    · simpa only [ofLeftHomLeibnizAlgebra_bracket, ofLeftHomLeibnizAlgebra_twistPow,
        koszulSign_zero_left, one_smul] using h x y
    · rw [(mem_purelyEvenGrading_one_iff R L).mp hx]; simp

theorem isGenAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_one_eq_zero
    {H : LeftHomLeibnizAlgebra R L} {lam mu gam : R} {k : ℕ} {D : L →ₗ[R] L}
    (hD : (ofLeftHomLeibnizAlgebra H).IsGenAlphaPowHomogDerivation lam mu gam k 1 D) : D = 0 :=
  eq_zero_of_isHomogeneous_one_purelyEven hD.2.1

theorem isAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_zero_iff
    (H : LeftHomLeibnizAlgebra R L) (k : ℕ) (D : L →ₗ[R] L) :
    (ofLeftHomLeibnizAlgebra H).IsAlphaPowHomogDerivation k 0 D ↔ H.IsAlphaPowDerivation k D :=
  (isAlphaPowHomogDerivation_iff_gen _ _ _ _).trans <|
    (isGenAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_zero_iff H 1 1 1 k D).trans
      (LeftHomLeibnizAlgebra.isAlphaPowDerivation_iff_gen H k D).symm

theorem isAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_one_iff
    (H : LeftHomLeibnizAlgebra R L) (k : ℕ) (D : L →ₗ[R] L) :
    (ofLeftHomLeibnizAlgebra H).IsAlphaPowHomogDerivation k 1 D ↔ D = 0 :=
  ⟨fun hD ↦ eq_zero_of_isHomogeneous_one_purelyEven hD.2.1, fun h ↦ h ▸
    isAlphaPowHomogDerivation_iff.mpr ⟨by simp, TauCeti.LinearMap.isHomogeneous_zero _ _ 1,
      fun _ _ _ _ ↦ by simp⟩⟩

theorem isAlphaPowHomogCentroid_ofLeftHomLeibnizAlgebra_zero_iff
    (H : LeftHomLeibnizAlgebra R L) (k : ℕ) (D : L →ₗ[R] L) :
    (ofLeftHomLeibnizAlgebra H).IsAlphaPowHomogCentroid k 0 D ↔ H.IsAlphaPowCentroid k D := by
  rw [isAlphaPowHomogCentroid_iff_gen, LeftHomLeibnizAlgebra.isAlphaPowCentroid_iff_gen,
    isGenAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_zero_iff,
    isGenAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_zero_iff]

theorem isAlphaPowHomogCentroid_ofLeftHomLeibnizAlgebra_one_iff
    (H : LeftHomLeibnizAlgebra R L) (k : ℕ) (D : L →ₗ[R] L) :
    (ofLeftHomLeibnizAlgebra H).IsAlphaPowHomogCentroid k 1 D ↔ D = 0 :=
  ⟨fun hD ↦ eq_zero_of_isHomogeneous_one_purelyEven hD.2.1, fun h ↦ h ▸
    isAlphaPowHomogCentroid_iff.mpr ⟨by simp, TauCeti.LinearMap.isHomogeneous_zero _ _ 1,
      fun _ _ _ _ ↦ by simp⟩⟩

theorem isAlphaPowHomogCentralDerivation_ofLeftHomLeibnizAlgebra_zero_iff
    (H : LeftHomLeibnizAlgebra R L) (k : ℕ) (D : L →ₗ[R] L) :
    (ofLeftHomLeibnizAlgebra H).IsAlphaPowHomogCentralDerivation k 0 D ↔
      H.IsAlphaPowCentralDerivation k D := by
  rw [isAlphaPowHomogCentralDerivation_iff_der_and_centroid,
    LeftHomLeibnizAlgebra.isAlphaPowCentralDerivation_iff_der_and_centroid,
    isAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_zero_iff,
    isAlphaPowHomogCentroid_ofLeftHomLeibnizAlgebra_zero_iff]

theorem isAlphaPowHomogCentralDerivation_ofLeftHomLeibnizAlgebra_one_iff
    (H : LeftHomLeibnizAlgebra R L) (k : ℕ) (D : L →ₗ[R] L) :
    (ofLeftHomLeibnizAlgebra H).IsAlphaPowHomogCentralDerivation k 1 D ↔ D = 0 := by
  rw [isAlphaPowHomogCentralDerivation_iff_der_and_centroid,
    isAlphaPowHomogDerivation_ofLeftHomLeibnizAlgebra_one_iff,
    isAlphaPowHomogCentroid_ofLeftHomLeibnizAlgebra_one_iff, and_self]

end PurelyEvenBridge

section Examples

/-- Non-triviality of the inner derivation, derivation, centroid, and odd central derivation
submodules for the `(1 | 2)` odd Heisenberg superalgebra over any nontrivial commutative ring
`R`. -/
theorem heisenbergOdd_nonvacuity (R : Type*) [CommRing R] [Nontrivial R] :
    let _ := HomLieSuperalgebra.heisenbergOddHomLie R (1 : Rˣ) (1 : Rˣ)
    let _ : HomLieSuperalgebra.IsMultiplicative R (prodGrading R R (R × R)) :=
      (HomLieSuperalgebra.heisenbergOddHomLie_props R 1 1).1.toIsMultiplicative
    let H := ofHomLieSuperalgebra (prodGrading R R (R × R))
    let _ : H.IsMultiplicative := isMultiplicative_ofHomLieSuperalgebra _
    H.innerDerivationSubmodule ≠ ⊥ ∧ H.alphaPowHomogCentroidSubmodule 0 0 ≠ ⊥ ∧
      H.alphaPowHomogCentralDerivationSubmodule 0 1 ≠ ⊥ ∧ H.derivationSubmodule ≠ ⊥ := by
  intro _ _ H _; let Ω := ↥(twistCommutantSubmodule H.twist)
  have hatw : H.twist (0, (1, 0)) = (0, (1, 0)) := by
    change (HomLieSuperalgebra.heisenbergOddHomLie R 1 1).twist (0, (1, 0)) = (0, (1, 0)); simp
  have had0_mem := H.adK_mem_innerDerivationSubmodule 0 (by simp :
    ((0 : R), ((1 : R), (0 : R))) ∈ prodGrading R R (R × R) 1) hatw
  have had0_ne : (⟨H.adK 0 (0, (1, 0)), H.adK_mem_twistCommutantSubmodule 0 hatw⟩ : Ω) ≠ 0 := by
    intro h0
    have hv := congrArg Prod.fst (LinearMap.congr_fun (congrArg Subtype.val h0) (0, (0, 1)))
    change (1 : R) * 1 + 0 * 0 = 0 at hv; simp at hv
  let Z : (R × (R × R)) →ₗ[R] (R × (R × R)) :=
    { toFun := fun x ↦ (x.2.1, (0, 0)), map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  have hZ_comm : Z ∈ twistCommutantSubmodule H.twist :=
    mem_twistCommutantSubmodule_iff.mpr (LinearMap.ext fun _ ↦ by simp [Z, H])
  have hZ_mem : (⟨Z, hZ_comm⟩ : Ω) ∈ H.alphaPowHomogCentralDerivationSubmodule 0 1 := by
    rw [mem_alphaPowHomogCentralDerivationSubmodule_iff, isAlphaPowHomogCentralDerivation_iff]
    refine ⟨mem_twistCommutantSubmodule_iff.mp hZ_comm,
      TauCeti.LinearMap.isHomogeneous_def.mpr fun i x hx ↦ ?_, fun _ _ _ _ ↦ ⟨rfl,
        Prod.ext (by change (0 : R) * (H.twistPow 0 _).2.2 + 0 * (H.twistPow 0 _).2.1 = 0; ring)
          rfl, Prod.ext (by change (H.twistPow 0 _).2.1 * (0 : R) +
            (H.twistPow 0 _).2.2 * 0 = 0; ring) rfl⟩⟩
    rcases eq_zero_or_eq_one i with rfl | rfl
    · rw [mem_prodGrading_zero_iff] at hx; rw [zero_add, mem_prodGrading_one_iff]
      change (Z x).1 = 0; simpa [Z] using congrArg Prod.fst hx
    · rw [show (1 : ZMod 2) + 1 = 0 by decide, mem_prodGrading_zero_iff]; rfl
  have hZ_ne : (⟨Z, hZ_comm⟩ : Ω) ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg Prod.fst (LinearMap.congr_fun (congrArg Subtype.val h0) (0, (1, 0))))
  have hid_mem : (⟨LinearMap.id, one_mem_twistCommutantSubmodule H.twist⟩ : Ω) ∈
      H.alphaPowHomogCentroidSubmodule 0 0 := by
    simpa only [one_smul] using H.smul_id_mem_alphaPowHomogCentroidSubmodule_zero 1
  have hid_ne : (⟨LinearMap.id, one_mem_twistCommutantSubmodule H.twist⟩ : Ω) ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg Prod.fst (LinearMap.congr_fun (congrArg Subtype.val h0) (1, (0, 0))))
  exact ⟨submodule_ne_bot_of_mem_ne_zero had0_mem had0_ne,
    submodule_ne_bot_of_mem_ne_zero hid_mem hid_ne, submodule_ne_bot_of_mem_ne_zero hZ_mem hZ_ne,
    submodule_ne_bot_of_mem_ne_zero (H.innerDerivationSubmodule_le_derivationSubmodule had0_mem)
      had0_ne⟩

/-- Non-identity twist and non-triviality of the derivation and centroid submodules on
`ofHomLieSuperalgebra (affineSuperHomLie ℤ (-1))`. -/
theorem affineSuperHomLie_nonvacuity :
    let _ := HomLieSuperalgebra.affineSuperHomLie ℤ (-1 : ℤˣ)
    let _ : HomLieSuperalgebra.IsMultiplicative ℤ (prodGrading ℤ ℤ ℤ) :=
      (HomLieSuperalgebra.isRegular_affineSuperHomLie ℤ (-1)).toIsMultiplicative
    let H := ofHomLieSuperalgebra (prodGrading ℤ ℤ ℤ)
    let _ : H.IsMultiplicative := isMultiplicative_ofHomLieSuperalgebra _
    H.twist ≠ LinearMap.id ∧ H.innerDerivationSubmodule ≠ ⊥ ∧
      H.derivationSubmodule ≠ ⊥ ∧ H.centroidSubmodule ≠ ⊥ := by
  intro _ _ H _; let Ω := ↥(twistCommutantSubmodule H.twist)
  have htw_ne : H.twist ≠ LinearMap.id := fun h ↦ by
    have hv := congrArg Prod.snd (LinearMap.congr_fun h (0, 1))
    change ((-1 : ℤˣ) : ℤ) * 1 = 1 at hv; norm_num at hv
  have hatw : H.twist (1, 0) = (1, 0) := by
    change (HomLieSuperalgebra.affineSuperHomLie ℤ (-1 : ℤˣ)).twist (1, 0) = (1, 0); simp
  have had0_mem := H.adK_mem_innerDerivationSubmodule 0 (by simp :
    ((1 : ℤ), (0 : ℤ)) ∈ prodGrading ℤ ℤ ℤ 0) hatw
  have had0_ne : (⟨H.adK 0 (1, 0), H.adK_mem_twistCommutantSubmodule 0 hatw⟩ : Ω) ≠ 0 := by
    intro h0
    have hv := congrArg Prod.snd (LinearMap.congr_fun (congrArg Subtype.val h0) (0, 1))
    change (1 : ℤ) * 1 - 0 * 0 = 0 at hv; norm_num at hv
  have hid_mem : (⟨LinearMap.id, one_mem_twistCommutantSubmodule H.twist⟩ : Ω) ∈
      H.centroidSubmodule := by
    simpa only [one_smul] using H.smul_id_mem_centroidSubmodule 1
  have hid_ne : (⟨LinearMap.id, one_mem_twistCommutantSubmodule H.twist⟩ : Ω) ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg Prod.fst (LinearMap.congr_fun (congrArg Subtype.val h0) (1, 0)))
  exact ⟨htw_ne, submodule_ne_bot_of_mem_ne_zero had0_mem had0_ne,
    submodule_ne_bot_of_mem_ne_zero (H.innerDerivationSubmodule_le_derivationSubmodule had0_mem)
      had0_ne, submodule_ne_bot_of_mem_ne_zero hid_mem hid_ne⟩

end Examples

end Superalgebra.LeftHomLeibnizSuperalgebra
