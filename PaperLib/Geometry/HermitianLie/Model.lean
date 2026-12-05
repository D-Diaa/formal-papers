module

public import PaperLib.Geometry.HermitianLie.Basic

/-!
# Structure Constants and Universal Realization of Hermitian Metric Lie Algebras

Universal realization of complex structure-constant tensors `(C, D)` as genuine
`2 * n`-dimensional real metric Lie algebras with integrable orthogonal complex structure and
standard unitary frame:

1. **Structure constants (`LieAlgebra.HermitianLieConstants` and
   `UnitaryFrame.toHermitianLieConstants`)**:
   Every pair of complex tensors `C D : Fin n → Fin n → Fin n → ℂ` satisfying skew-symmetry of
   `C` in its lower indices together with the three first Bianchi / Jacobi identities
   (`bianchi_CC`, `bianchi_CD`, `bianchi_CDbar`) forms a `HermitianLieConstants n`, and every
   unitary frame `e : J.UnitaryFrame n` extracts one via `e.toHermitianLieConstants`.
2. **Universal realization (`LieAlgebra.HermitianLieModel`, `hermitianStructure`, `stdFrame`)**:
   Every `K : HermitianLieConstants n` is realized as a genuine `2 * n`-dimensional real metric Lie
   algebra `HermitianLieModel K` (carried by `EuclideanSpace ℂ (Fin n)` with real inner product
   `⟪x, y⟫_ℝ = ∑ i, (y i * star (x i)).re`), equipped with the canonical integrable orthogonal
   complex structure `hermitianStructure K` (`x ↦ Complex.I • x`) and unitary `(1, 0)`-frame
   `stdFrame K` satisfying `(stdFrame K).structC = K.C`, `(stdFrame K).structD = K.D`,
   `(stdFrame K).toHermitianLieConstants = K`, the unimodularity criterion `isUnimodular_iff`,
   and the abelian characterization `isLieAbelian_iff`.

## Main declarations

- `LieAlgebra.HermitianLieConstants`, `LieAlgebra.HermitianLieConstants.ext`,
  `LieAlgebra.HermitianLieConstants.C_self`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.toHermitianLieConstants`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.toHermitianLieConstants_C`,
  `LieAlgebra.HermitianStructure.UnitaryFrame.toHermitianLieConstants_D`.
- `LieAlgebra.HermitianLieModel`, `LieAlgebra.HermitianLieModel.toEuclidean`,
  `LieAlgebra.HermitianLieModel.ofEuclidean`, `LieAlgebra.HermitianLieModel.ext`,
  `LieAlgebra.HermitianLieModel.toEuclidean_ofEuclidean`,
  `LieAlgebra.HermitianLieModel.ofEuclidean_toEuclidean`,
  `LieAlgebra.HermitianLieModel.modelBracket`, `LieAlgebra.HermitianLieModel.euclideanEquiv`,
  `LieAlgebra.HermitianLieModel.finrank_eq_two_mul`, `LieAlgebra.HermitianLieModel.inner_eq_sum`,
  `LieAlgebra.HermitianLieModel.toEuclidean_lie`, `LieAlgebra.HermitianLieModel.mulI`,
  `LieAlgebra.HermitianLieModel.hermitianStructure`, `LieAlgebra.HermitianLieModel.stdBasisReal`,
  `LieAlgebra.HermitianLieModel.stdBasisImag`, `LieAlgebra.HermitianLieModel.stdFrameVec`,
  `LieAlgebra.HermitianLieModel.stdFrame`, `LieAlgebra.HermitianLieModel.structC_stdFrame`,
  `LieAlgebra.HermitianLieModel.structD_stdFrame`,
  `LieAlgebra.HermitianLieModel.toHermitianLieConstants_stdFrame`,
  `LieAlgebra.HermitianLieModel.isUnimodular_iff`,
  `LieAlgebra.HermitianLieModel.isLieAbelian_iff`.
-/

@[expose] public section

open scoped InnerProductSpace TensorProduct

noncomputable section

namespace LieAlgebra

/-! ### 1. Hermitian Structure Constants and Universal Realization -/

/-- Valid complex structure constants `(C, D)` of a `2 * n`-dimensional Hermitian Lie algebra in
a unitary `(1, 0)`-frame, satisfying lower-index skew-symmetry of `C` and the three first
Bianchi / Jacobi identities. -/
@[ext]
structure HermitianLieConstants (n : ℕ) where
  /-- The `(1, 0)`-type structure constants `C^j_{ik}`. -/
  C : Fin n → Fin n → Fin n → ℂ
  /-- The mixed-type structure constants `D^j_{ik}`. -/
  D : Fin n → Fin n → Fin n → ℂ
  /-- Skew-symmetry of `C` in its lower indices: `C^j_{ik} = -C^j_{ki}`. -/
  C_skew : ∀ j i k, C j i k = -C j k i
  /-- `(3, 0)` first Bianchi / Jacobi identity. -/
  bianchi_CC : ∀ i j k l,
    ∑ r : Fin n, (C r i j * C l r k + C r j k * C l r i + C r k i * C l r j) = 0
  /-- `(2, 1)` antiholomorphic first Bianchi / Jacobi identity. -/
  bianchi_CD : ∀ i j k l,
    ∑ r : Fin n, (C r i k * D l j r + D r j i * D l r k - D r j k * D l r i) = 0
  /-- `(2, 1)` holomorphic first Bianchi / Jacobi identity. -/
  bianchi_CDbar : ∀ i j k l,
    ∑ r : Fin n, (C r i k * star (D r j l) - C j r k * star (D i r l) +
      C j r i * star (D k r l) - D l r i * star (D k j r) + D l r k * star (D i j r)) = 0

namespace HermitianLieConstants

/-- Diagonal vanishing `C^j_{ii} = 0` from lower-index skew-symmetry. -/
@[simp, grind =]
theorem C_self {n : ℕ} (K : HermitianLieConstants n) (j i : Fin n) : K.C j i i = 0 := by
  have h := K.C_skew j i i
  have h2 : (2 : ℂ) * K.C j i i = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

end HermitianLieConstants

namespace HermitianStructure.UnitaryFrame

/-- Extract the `HermitianLieConstants n` carried by a unitary frame `e : J.UnitaryFrame n`. -/
def toHermitianLieConstants {L : Type*} [PaperLib.NormedLieRing L] [InnerProductLieAlgebra ℝ L]
    {J : HermitianStructure L} {n : ℕ} (e : J.UnitaryFrame n) : HermitianLieConstants n where
  C := e.structC
  D := e.structD
  C_skew := e.structC_skew
  bianchi_CC := e.bianchi_CC
  bianchi_CD i j k l := by
    rw [← e.bianchi_CD l i k j]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  bianchi_CDbar i j k l := by
    rw [← e.bianchi_CDbar l i k j]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [e.structC_skew j r k, e.structC_skew j r i]; ring

@[simp, grind =]
theorem toHermitianLieConstants_C {L : Type*} [PaperLib.NormedLieRing L]
    [InnerProductLieAlgebra ℝ L] {J : HermitianStructure L} {n : ℕ} (e : J.UnitaryFrame n) :
    e.toHermitianLieConstants.C = e.structC := rfl

@[simp, grind =]
theorem toHermitianLieConstants_D {L : Type*} [PaperLib.NormedLieRing L]
    [InnerProductLieAlgebra ℝ L] {J : HermitianStructure L} {n : ℕ} (e : J.UnitaryFrame n) :
    e.toHermitianLieConstants.D = e.structD := rfl

end HermitianStructure.UnitaryFrame

section ComplexModelBracket

private def brW {n : ℕ} (K : HermitianLieConstants n)
    (p q : (Fin n → ℂ) × (Fin n → ℂ)) : (Fin n → ℂ) × (Fin n → ℂ) :=
  (fun k ↦ ∑ a : Fin n, ∑ b : Fin n,
      (K.C k a b * p.1 a * q.1 b + star (K.D a k b) * p.1 a * q.2 b -
        star (K.D b k a) * p.2 a * q.1 b),
   fun k ↦ ∑ a : Fin n, ∑ b : Fin n,
      (star (K.C k a b) * p.2 a * q.2 b + K.D a k b * p.2 a * q.1 b -
        K.D b k a * p.1 a * q.2 b))

private lemma brW_add_left {n : ℕ} (K : HermitianLieConstants n)
    (p₁ p₂ q : (Fin n → ℂ) × (Fin n → ℂ)) :
    brW K (p₁ + p₂) q = brW K p₁ q + brW K p₂ q := by
  ext k <;> simp only [brW, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma brW_add_right {n : ℕ} (K : HermitianLieConstants n)
    (p q₁ q₂ : (Fin n → ℂ) × (Fin n → ℂ)) :
    brW K p (q₁ + q₂) = brW K p q₁ + brW K p q₂ := by
  ext k <;> simp only [brW, Prod.fst_add, Prod.snd_add, Pi.add_apply, ← Finset.sum_add_distrib] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma brW_smul_left {n : ℕ} (K : HermitianLieConstants n) (c : ℂ)
    (p q : (Fin n → ℂ) × (Fin n → ℂ)) :
    brW K (c • p) q = c • brW K p q := by
  ext k <;> simp only [brW, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma brW_smul_right {n : ℕ} (K : HermitianLieConstants n) (c : ℂ)
    (p q : (Fin n → ℂ) × (Fin n → ℂ)) :
    brW K p (c • q) = c • brW K p q := by
  ext k <;> simp only [brW, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma brW_neg_right {n : ℕ} (K : HermitianLieConstants n)
    (p q : (Fin n → ℂ) × (Fin n → ℂ)) : brW K p (-q) = -brW K p q := by
  simpa only [neg_one_smul] using brW_smul_right K (-1) p q

private lemma brW_sum_right {n : ℕ} {ι : Type*} (K : HermitianLieConstants n)
    (p : (Fin n → ℂ) × (Fin n → ℂ)) (s : Finset ι) (f : ι → (Fin n → ℂ) × (Fin n → ℂ)) :
    brW K p (∑ i ∈ s, f i) = ∑ i ∈ s, brW K p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => ext k <;> simp [brW]
  | insert i s hi ih => rw [Finset.sum_insert hi, brW_add_right, ih, Finset.sum_insert hi]

private lemma brW_skew {n : ℕ} (K : HermitianLieConstants n)
    (p q : (Fin n → ℂ) × (Fin n → ℂ)) : brW K p q = -brW K q p := by
  ext k
  · simp only [brW, Prod.fst_neg, Pi.neg_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [K.C_skew k b a]; ring
  · simp only [brW, Prod.snd_neg, Pi.neg_apply, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [K.C_skew k b a, star_neg]; ring

private lemma brW_self {n : ℕ} (K : HermitianLieConstants n) (p : (Fin n → ℂ) × (Fin n → ℂ)) :
    brW K p p = 0 := by
  have h := brW_skew K p p
  have h2 : (2 : ℂ) • brW K p p = 0 := by
    rw [two_smul]; nth_rw 2 [h]; exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

private def conjW {n : ℕ} (p : (Fin n → ℂ) × (Fin n → ℂ)) : (Fin n → ℂ) × (Fin n → ℂ) :=
  (fun k ↦ star (p.2 k), fun k ↦ star (p.1 k))

private lemma conjW_involutive {n : ℕ} (p : (Fin n → ℂ) × (Fin n → ℂ)) :
    conjW (conjW p) = p := by ext k <;> simp [conjW]

private lemma conjW_add {n : ℕ} (p q : (Fin n → ℂ) × (Fin n → ℂ)) :
    conjW (p + q) = conjW p + conjW q := by ext k <;> simp [conjW]

private lemma conjW_brW {n : ℕ} (K : HermitianLieConstants n)
    (p q : (Fin n → ℂ) × (Fin n → ℂ)) :
    conjW (brW K p q) = brW K (conjW p) (conjW q) := by
  ext k <;> simp only [conjW, brW, star_sum, star_sub, star_add, star_mul, star_star] <;>
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private def eL {n : ℕ} (i : Fin n) : (Fin n → ℂ) × (Fin n → ℂ) := (Pi.single i 1, 0)

private def eR {n : ℕ} (i : Fin n) : (Fin n → ℂ) × (Fin n → ℂ) := (0, Pi.single i 1)

private lemma conjW_eL {n : ℕ} (i : Fin n) : conjW (eL i) = eR i := by
  ext k <;> by_cases h : k = i <;> simp [conjW, eL, eR, h]

private lemma conjW_eR {n : ℕ} (i : Fin n) : conjW (eR i) = eL i := by
  rw [← conjW_eL, conjW_involutive]

private lemma eL_fst {n : ℕ} (i l : Fin n) : (eL i).1 l = if l = i then 1 else 0 := by
  simp [eL, Pi.single_apply]

private lemma eL_snd {n : ℕ} (i l : Fin n) : (eL i).2 l = 0 := rfl

private lemma eR_fst {n : ℕ} (i l : Fin n) : (eR i).1 l = 0 := rfl

private lemma eR_snd {n : ℕ} (i l : Fin n) : (eR i).2 l = if l = i then 1 else 0 := by
  simp [eR, Pi.single_apply]

private lemma brW_eL_eL {n : ℕ} (K : HermitianLieConstants n) (i k : Fin n) :
    brW K (eL i) (eL k) = ∑ r : Fin n, K.C r i k • eL r := by
  ext l
  · simp only [brW, eL, Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, mul_zero, sub_zero, add_zero]
    rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
    · rw [Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ k)).elim)]
      · simp [Pi.single_apply]
      · intro b _ hbk; simp [hbk]
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_apply, hai]
  · simp [brW, eL, Prod.snd_sum]

private lemma brW_eL_eR {n : ℕ} (K : HermitianLieConstants n) (i j : Fin n) :
    brW K (eL i) (eR j) = ∑ r : Fin n, (star (K.D i r j) • eL r - K.D j r i • eR r) := by
  ext l
  · simp only [brW, eL, eR, Prod.fst_sum, Prod.fst_sub, Prod.smul_fst, Finset.sum_apply,
      Pi.zero_apply, mul_zero, zero_mul, sub_zero, zero_add]
    rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
    · rw [Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ j)).elim)]
      · simp [Pi.single_apply]
      · intro b _ hbj; simp [hbj]
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_apply, hai]
  · simp only [brW, eL, eR, Prod.snd_sum, Prod.snd_sub, Prod.smul_snd, Finset.sum_apply,
      Pi.zero_apply, mul_zero, zero_mul, zero_add, zero_sub]
    rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
    · rw [Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ j)).elim)]
      · simp [Pi.single_apply]
      · intro b _ hbj; simp [hbj]
    · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [Pi.single_apply, hai]

private lemma brW_eR_eL {n : ℕ} (K : HermitianLieConstants n) (i j : Fin n) :
    brW K (eR i) (eL j) = ∑ r : Fin n, (-star (K.D j r i) • eL r + K.D i r j • eR r) := by
  rw [brW_skew, brW_eL_eR]
  ext l <;> simp [Prod.fst_sum, Prod.snd_sum, eL_fst, eR_fst, eL_snd, eR_snd]

private def jacW {n : ℕ} (K : HermitianLieConstants n)
    (p q r : (Fin n → ℂ) × (Fin n → ℂ)) : (Fin n → ℂ) × (Fin n → ℂ) :=
  brW K p (brW K q r) + brW K q (brW K r p) + brW K r (brW K p q)

private lemma jacW_cycle {n : ℕ} (K : HermitianLieConstants n)
    (p q r : (Fin n → ℂ) × (Fin n → ℂ)) : jacW K q r p = jacW K p q r := by
  simp only [jacW]; abel

private lemma jacW_swap12 {n : ℕ} (K : HermitianLieConstants n)
    (p q r : (Fin n → ℂ) × (Fin n → ℂ)) : jacW K q p r = -jacW K p q r := by
  simp only [jacW]
  have h1 : brW K q (brW K p r) = -brW K q (brW K r p) := by rw [brW_skew K p r, brW_neg_right]
  have h2 : brW K p (brW K r q) = -brW K p (brW K q r) := by rw [brW_skew K r q, brW_neg_right]
  have h3 : brW K r (brW K q p) = -brW K r (brW K p q) := by rw [brW_skew K q p, brW_neg_right]
  rw [h1, h2, h3]; abel

private lemma jacW_swap23 {n : ℕ} (K : HermitianLieConstants n)
    (p q r : (Fin n → ℂ) × (Fin n → ℂ)) : jacW K p r q = -jacW K p q r := by
  rw [← jacW_cycle, jacW_swap12, jacW_cycle]

private lemma conjW_jacW {n : ℕ} (K : HermitianLieConstants n)
    (p q r : (Fin n → ℂ) × (Fin n → ℂ)) :
    conjW (jacW K p q r) = jacW K (conjW p) (conjW q) (conjW r) := by
  simp only [jacW, conjW_add, conjW_brW]

private lemma brW_eL_eL_fst {n : ℕ} (K : HermitianLieConstants n) (i k j : Fin n) :
    (brW K (eL i) (eL k)).1 j = K.C j i k := by rw [brW_eL_eL, Prod.fst_sum]; simp [eL_fst]

private lemma brW_eL_eL_snd {n : ℕ} (K : HermitianLieConstants n) (i k j : Fin n) :
    (brW K (eL i) (eL k)).2 j = 0 := by rw [brW_eL_eL, Prod.snd_sum]; simp [eL_snd]

private lemma brW_eL_eR_fst {n : ℕ} (K : HermitianLieConstants n) (i k j : Fin n) :
    (brW K (eL i) (eR k)).1 j = star (K.D i j k) := by
  rw [brW_eL_eR, Prod.fst_sum]; simp [eL_fst, eR_fst]

private lemma brW_eL_eR_snd {n : ℕ} (K : HermitianLieConstants n) (i k j : Fin n) :
    (brW K (eL i) (eR k)).2 j = -K.D k j i := by
  rw [brW_eL_eR, Prod.snd_sum]; simp [eL_snd, eR_snd]

private lemma brW_eR_eL_fst {n : ℕ} (K : HermitianLieConstants n) (i k j : Fin n) :
    (brW K (eR i) (eL k)).1 j = -star (K.D k j i) := by
  rw [brW_eR_eL, Prod.fst_sum]; simp [eL_fst, eR_fst]

private lemma brW_eR_eL_snd {n : ℕ} (K : HermitianLieConstants n) (i k j : Fin n) :
    (brW K (eR i) (eL k)).2 j = K.D i j k := by
  rw [brW_eR_eL, Prod.snd_sum]; simp [eL_snd, eR_snd]

private lemma jacW_eL_eL_eL {n : ℕ} (K : HermitianLieConstants n) (i j k : Fin n) :
    jacW K (eL i) (eL j) (eL k) = 0 := by
  have hbr (a b c : Fin n) : brW K (eL a) (brW K (eL b) (eL c)) =
      ∑ r : Fin n, K.C r b c • brW K (eL a) (eL r) := by
    rw [brW_eL_eL, brW_sum_right]
    exact Finset.sum_congr rfl fun r _ ↦ brW_smul_right K _ _ _
  rw [jacW, hbr, hbr, hbr]
  ext l
  · simp only [Prod.fst_add, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Prod.fst_zero,
      Pi.zero_apply, ← Finset.sum_add_distrib]
    rw [← neg_zero, ← K.bianchi_CC i j k l, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change K.C r j k * (brW K (eL i) (eL r)).1 l + K.C r k i * (brW K (eL j) (eL r)).1 l +
      K.C r i j * (brW K (eL k) (eL r)).1 l = _
    rw [brW_eL_eL_fst, brW_eL_eL_fst, brW_eL_eL_fst,
      K.C_skew l i r, K.C_skew l j r, K.C_skew l k r]; ring
  · simp [Prod.snd_sum, brW_eL_eL_snd]

private lemma jacW_eL_eL_eR {n : ℕ} (K : HermitianLieConstants n) (i k l : Fin n) :
    jacW K (eL i) (eL k) (eR l) = 0 := by
  have h1 : brW K (eL i) (brW K (eL k) (eR l)) =
      ∑ r : Fin n, (star (K.D k r l) • brW K (eL i) (eL r) -
        K.D l r k • brW K (eL i) (eR r)) := by
    rw [brW_eL_eR, brW_sum_right]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [sub_eq_add_neg, brW_add_right, brW_neg_right, brW_smul_right, brW_smul_right,
      sub_eq_add_neg]
  have h2 : brW K (eL k) (brW K (eR l) (eL i)) =
      ∑ r : Fin n, (-star (K.D i r l) • brW K (eL k) (eL r) +
        K.D l r i • brW K (eL k) (eR r)) := by
    rw [brW_eR_eL, brW_sum_right]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [brW_add_right, brW_smul_right, brW_smul_right]
  have h3 : brW K (eR l) (brW K (eL i) (eL k)) =
      ∑ r : Fin n, K.C r i k • brW K (eR l) (eL r) := by
    rw [brW_eL_eL, brW_sum_right]
    exact Finset.sum_congr rfl fun r _ ↦ brW_smul_right K _ _ _
  rw [jacW, h1, h2, h3]
  ext j
  · simp only [Prod.fst_add, Prod.fst_sum, Finset.sum_apply, Prod.fst_sub, Prod.smul_fst,
      Prod.fst_zero, Pi.zero_apply, ← Finset.sum_add_distrib]
    rw [← neg_zero, ← K.bianchi_CDbar i j k l, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change star (K.D k r l) * (brW K (eL i) (eL r)).1 j -
        K.D l r k * (brW K (eL i) (eR r)).1 j +
        (-star (K.D i r l) * (brW K (eL k) (eL r)).1 j +
        K.D l r i * (brW K (eL k) (eR r)).1 j) +
        K.C r i k * (brW K (eR l) (eL r)).1 j = _
    rw [brW_eL_eL_fst, brW_eL_eR_fst, brW_eL_eL_fst, brW_eL_eR_fst, brW_eR_eL_fst,
      K.C_skew j i r, K.C_skew j k r]; ring
  · simp only [Prod.snd_add, Prod.snd_sum, Finset.sum_apply, Prod.snd_sub, Prod.smul_snd,
      Prod.snd_zero, Pi.zero_apply, ← Finset.sum_add_distrib]
    rw [← K.bianchi_CD i j k l]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change star (K.D k r l) * (brW K (eL i) (eL r)).2 j -
        K.D l r k * (brW K (eL i) (eR r)).2 j +
        (-star (K.D i r l) * (brW K (eL k) (eL r)).2 j +
        K.D l r i * (brW K (eL k) (eR r)).2 j) +
        K.C r i k * (brW K (eR l) (eL r)).2 j = _
    rw [brW_eL_eL_snd, brW_eL_eR_snd, brW_eL_eL_snd, brW_eL_eR_snd, brW_eR_eL_snd]; ring

private lemma jacW_eq_zero {n : ℕ} (K : HermitianLieConstants n)
    (p q r : (Fin n → ℂ) × (Fin n → ℂ)) : jacW K p q r = 0 := by
  have hdec (u : (Fin n → ℂ) × (Fin n → ℂ)) : u = ∑ i : Fin n, (u.1 i • eL i + u.2 i • eR i) := by
    ext k <;> simp [Prod.fst_sum, Prod.snd_sum, eL_fst, eR_fst, eL_snd, eR_snd]
  have hj1 (a b c₁ c₂ : (Fin n → ℂ) × (Fin n → ℂ)) :
      jacW K a b (c₁ + c₂) = jacW K a b c₁ + jacW K a b c₂ := by
    simp only [jacW, brW_add_left, brW_add_right]; abel
  have hj_add_mid (a b₁ b₂ c : (Fin n → ℂ) × (Fin n → ℂ)) :
      jacW K a (b₁ + b₂) c = jacW K a b₁ c + jacW K a b₂ c := by
    rw [← neg_inj, ← jacW_swap23 K a (b₁ + b₂) c, neg_add, ← jacW_swap23 K a b₁ c,
      ← jacW_swap23 K a b₂ c, hj1]
  have hj_add_left (a₁ a₂ b c : (Fin n → ℂ) × (Fin n → ℂ)) :
      jacW K (a₁ + a₂) b c = jacW K a₁ b c + jacW K a₂ b c := by
    rw [← neg_inj, ← jacW_swap12 K (a₁ + a₂) b c, neg_add, ← jacW_swap12 K a₁ b c,
      ← jacW_swap12 K a₂ b c, hj_add_mid]
  have hj_smul_right (s : ℂ) (a b c : (Fin n → ℂ) × (Fin n → ℂ)) :
      jacW K a b (s • c) = s • jacW K a b c := by
    simp only [jacW, brW_smul_left, brW_smul_right, smul_add]
  have hj_smul_mid (s : ℂ) (a b c : (Fin n → ℂ) × (Fin n → ℂ)) :
      jacW K a (s • b) c = s • jacW K a b c := by
    rw [← neg_inj, ← jacW_swap23 K a (s • b) c, ← smul_neg, ← jacW_swap23 K a b c, hj_smul_right]
  have hj_smul_left (s : ℂ) (a b c : (Fin n → ℂ) × (Fin n → ℂ)) :
      jacW K (s • a) b c = s • jacW K a b c := by
    rw [← neg_inj, ← jacW_swap12 K (s • a) b c, ← smul_neg, ← jacW_swap12 K a b c, hj_smul_mid]
  have hj_sum_left (f : Fin n → (Fin n → ℂ) × (Fin n → ℂ)) (b c : (Fin n → ℂ) × (Fin n → ℂ)) :
      jacW K (∑ x : Fin n, f x) b c = ∑ x : Fin n, jacW K (f x) b c := by
    classical
    exact Finset.univ.induction_on (by simpa using hj_smul_left 0 0 b c)
      fun x s hx ih ↦ by rw [Finset.sum_insert hx, hj_add_left, ih, Finset.sum_insert hx]
  have hj_sum_mid (a : (Fin n → ℂ) × (Fin n → ℂ)) (f : Fin n → (Fin n → ℂ) × (Fin n → ℂ))
      (c : (Fin n → ℂ) × (Fin n → ℂ)) :
      jacW K a (∑ x : Fin n, f x) c = ∑ x : Fin n, jacW K a (f x) c := by
    classical
    exact Finset.univ.induction_on (by simpa using hj_smul_mid 0 a 0 c)
      fun x s hx ih ↦ by rw [Finset.sum_insert hx, hj_add_mid, ih, Finset.sum_insert hx]
  have hj_sum_right (a b : (Fin n → ℂ) × (Fin n → ℂ)) (f : Fin n → (Fin n → ℂ) × (Fin n → ℂ)) :
      jacW K a b (∑ x : Fin n, f x) = ∑ x : Fin n, jacW K a b (f x) := by
    classical
    exact Finset.univ.induction_on (by simpa using hj_smul_right 0 a b 0)
      fun x s hx ih ↦ by rw [Finset.sum_insert hx, hj1, ih, Finset.sum_insert hx]
  have hconj_zero : conjW (0 : (Fin n → ℂ) × (Fin n → ℂ)) = 0 := by ext k <;> simp [conjW]
  have hRRR (i j l : Fin n) : jacW K (eR i) (eR j) (eR l) = 0 := by
    have hc := congrArg conjW (jacW_eL_eL_eL K i j l)
    rwa [conjW_jacW, conjW_eL, conjW_eL, conjW_eL, hconj_zero] at hc
  have hRRL (i j l : Fin n) : jacW K (eR i) (eR j) (eL l) = 0 := by
    have hc := congrArg conjW (jacW_eL_eL_eR K i j l)
    rwa [conjW_jacW, conjW_eL, conjW_eL, conjW_eR, hconj_zero] at hc
  have hLRL (i j l : Fin n) : jacW K (eL i) (eR j) (eL l) = 0 := by
    rw [jacW_swap23, jacW_eL_eL_eR, neg_zero]
  have hRLL (i j l : Fin n) : jacW K (eR i) (eL j) (eL l) = 0 := by
    rw [jacW_swap12, hLRL, neg_zero]
  have hRLR (i j l : Fin n) : jacW K (eR i) (eL j) (eR l) = 0 := by
    rw [jacW_swap23, hRRL, neg_zero]
  have hLRR (i j l : Fin n) : jacW K (eL i) (eR j) (eR l) = 0 := by
    rw [jacW_swap12, hRLR, neg_zero]
  conv_lhs => rw [hdec p, hdec q, hdec r]
  simp only [hj_sum_left, hj_add_left, hj_smul_left, hj_sum_mid, hj_add_mid, hj_smul_mid,
    hj_sum_right, hj1, hj_smul_right, hRRR, hRRL, hLRL, hRLL, hRLR, hLRR, jacW_eL_eL_eL,
    jacW_eL_eL_eR, smul_zero, add_zero, Finset.sum_const_zero]

private lemma brW_jacobi {n : ℕ} (K : HermitianLieConstants n)
    (p q r : (Fin n → ℂ) × (Fin n → ℂ)) :
    brW K p (brW K q r) = brW K (brW K p q) r + brW K q (brW K p r) := by
  have h := jacW_eq_zero K p q r
  simp only [jacW] at h
  have h1 : brW K r (brW K p q) = -brW K (brW K p q) r := brW_skew K _ _
  have h2 : brW K q (brW K r p) = -brW K q (brW K p r) := by rw [brW_skew K r p, brW_neg_right]
  rw [h1, h2] at h
  exact eq_of_sub_eq_zero (by linear_combination (norm := abel) h)

end ComplexModelBracket

/-- The canonical `2 * n`-dimensional real metric Lie algebra realizing a structure-constant
tensor `K : HermitianLieConstants n`, carried by `EuclideanSpace ℂ (Fin n)` with real inner
product `⟪x, y⟫_ℝ = ∑ i, (y i * star (x i)).re`, complex structure `x ↦ Complex.I • x`, and
real Lie bracket matching `(K.C, K.D)` in the standard unitary frame. -/
def HermitianLieModel {n : ℕ} (_K : HermitianLieConstants n) : Type :=
  EuclideanSpace ℂ (Fin n)

namespace HermitianLieModel

section Core

variable {n : ℕ} {K : HermitianLieConstants n}

/-- Underlying `EuclideanSpace ℂ (Fin n)` vector of an element of `HermitianLieModel K`. -/
def toEuclidean (x : HermitianLieModel K) : EuclideanSpace ℂ (Fin n) := x

/-- Construct an element of `HermitianLieModel K` from `EuclideanSpace ℂ (Fin n)`. -/
def ofEuclidean (x : EuclideanSpace ℂ (Fin n)) : HermitianLieModel K := x

/-- Extensionality for `HermitianLieModel K` by coordinates. -/
@[ext]
theorem ext {x y : HermitianLieModel K}
    (h : ∀ i : Fin n, x.toEuclidean i = y.toEuclidean i) : x = y :=
  PiLp.ext h

/-- Extracting the underlying `EuclideanSpace` vector from `ofEuclidean` is the identity. -/
@[simp, grind =]
theorem toEuclidean_ofEuclidean (x : EuclideanSpace ℂ (Fin n)) :
    (ofEuclidean (K := K) x).toEuclidean = x := rfl

/-- Wrapping a vector's `toEuclidean` image in `ofEuclidean` is the identity. -/
@[simp, grind =]
theorem ofEuclidean_toEuclidean (x : HermitianLieModel K) :
    ofEuclidean x.toEuclidean = x := rfl

private lemma invSqrt2_sq : ((1 / Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  push_cast; norm_num

private lemma invSqrt2_mul_self :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
  simpa only [sq] using invSqrt2_sq

private lemma invSqrt2_pow_four : (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) ^ 4 = (1 / 4 : ℂ) := by
  rw [← Complex.ofReal_pow, inv_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt (by norm_num)]
  push_cast; norm_num

private def embedE (x : EuclideanSpace ℂ (Fin n)) : (Fin n → ℂ) × (Fin n → ℂ) :=
  (fun i ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * x i,
   fun i ↦ ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (x i))

private lemma embedE_inj {x y : EuclideanSpace ℂ (Fin n)} (h : embedE x = embedE y) : x = y := by
  refine PiLp.ext fun i ↦ ?_
  have hi := congrArg (fun p : (Fin n → ℂ) × (Fin n → ℂ) ↦ p.1 i) h
  have hne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, div_eq_zero_iff]; norm_num
  exact mul_left_cancel₀ hne hi

private lemma embedE_add (x y : EuclideanSpace ℂ (Fin n)) :
    embedE (x + y) = embedE x + embedE y := by
  ext k
  · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * (x k + y k) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * x k + ((1 / Real.sqrt 2 : ℝ) : ℂ) * y k
    ring
  · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (x k + y k) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (x k) + ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (y k)
    rw [star_add]; ring

private lemma embedE_sub (x y : EuclideanSpace ℂ (Fin n)) :
    embedE (x - y) = embedE x - embedE y := by
  ext k
  · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * (x k - y k) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * x k - ((1 / Real.sqrt 2 : ℝ) : ℂ) * y k
    ring
  · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (x k - y k) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (x k) - ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (y k)
    rw [star_sub]; ring

private lemma embedE_smul (c : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal
    embedE (c • x) = (c : ℂ) • embedE x := by
  ext k
  · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((c : ℂ) * x k) =
      (c : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * x k)
    ring
  · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * star ((c : ℂ) * x k) =
      (c : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * star (x k))
    rw [star_mul, Complex.star_def, Complex.conj_ofReal]; ring

/-- Coordinate formula for the real Lie bracket on `EuclideanSpace ℂ (Fin n)` associated with
`K : HermitianLieConstants n`. -/
def modelBracket (K : HermitianLieConstants n)
    (x y : HermitianLieModel K) : HermitianLieModel K :=
  ofEuclidean (WithLp.toLp 2 fun k ↦
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      ∑ a : Fin n, ∑ b : Fin n,
        (K.C k a b * x.toEuclidean a * y.toEuclidean b +
          star (K.D a k b) * x.toEuclidean a * star (y.toEuclidean b) -
          star (K.D b k a) * star (x.toEuclidean a) * y.toEuclidean b))

private lemma embedE_modelBracket (K : HermitianLieConstants n)
    (x y : EuclideanSpace ℂ (Fin n)) :
    embedE (modelBracket K (ofEuclidean x) (ofEuclidean y)).toEuclidean =
      brW K (embedE x) (embedE y) := by
  have hconj : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  ext k
  · simp only [embedE, modelBracket, ofEuclidean, toEuclidean, brW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change ((1 / Real.sqrt 2 : ℝ) : ℂ) * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (K.C k a b * x a * y b + star (K.D a k b) * x a * star (y b) -
          star (K.D b k a) * star (x a) * y b)) = _
    ring
  · simp only [embedE, modelBracket, ofEuclidean, toEuclidean, brW, star_mul, star_sum,
      star_sub, star_add, star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hconj]; ring

private lemma embedE_modelBracket_apply (K : HermitianLieConstants n)
    (x y : HermitianLieModel K) :
    embedE (modelBracket K x y).toEuclidean =
      brW K (embedE x.toEuclidean) (embedE y.toEuclidean) :=
  embedE_modelBracket K x.toEuclidean y.toEuclidean

/-- Normed Lie ring structure on `HermitianLieModel K`. -/
instance instNormedLieRing : PaperLib.NormedLieRing (HermitianLieModel K) :=
  let instN : NormedAddCommGroup (EuclideanSpace ℂ (Fin n)) := inferInstance
  { toNormedAddCommGroup := instN
    bracket := modelBracket K
    add_lie := fun x y z ↦ by
      refine embedE_inj ?_
      change embedE (modelBracket K (ofEuclidean (x.toEuclidean + y.toEuclidean))
          (ofEuclidean z.toEuclidean)).toEuclidean = _
      rw [embedE_modelBracket, embedE_add, brW_add_left,
        ← embedE_modelBracket_apply, ← embedE_modelBracket_apply, ← embedE_add]; rfl
    lie_add := fun x y z ↦ by
      refine embedE_inj ?_
      change embedE (modelBracket K (ofEuclidean x.toEuclidean)
          (ofEuclidean (y.toEuclidean + z.toEuclidean))).toEuclidean = _
      rw [embedE_modelBracket, embedE_add, brW_add_right,
        ← embedE_modelBracket_apply, ← embedE_modelBracket_apply, ← embedE_add]; rfl
    lie_self := fun x ↦ by
      refine embedE_inj ?_
      change embedE (modelBracket K x x).toEuclidean = embedE 0
      rw [embedE_modelBracket_apply, brW_self]
      ext k <;> simp [embedE]
    leibniz_lie := fun x y z ↦ by
      refine embedE_inj ?_
      change embedE (modelBracket K x (modelBracket K y z)).toEuclidean =
        embedE ((modelBracket K (modelBracket K x y) z).toEuclidean +
          (modelBracket K y (modelBracket K x z)).toEuclidean)
      rw [embedE_modelBracket_apply, embedE_modelBracket_apply, embedE_add,
        embedE_modelBracket_apply, embedE_modelBracket_apply, embedE_modelBracket_apply,
        embedE_modelBracket_apply, brW_jacobi]
    exists_norm_lie_le := by
      let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal
      let _ : FiniteDimensional ℝ (EuclideanSpace ℂ (Fin n)) :=
        Module.Finite.trans ℂ (EuclideanSpace ℂ (Fin n))
      let B : EuclideanSpace ℂ (Fin n) →ₗ[ℝ] EuclideanSpace ℂ (Fin n) →ₗ[ℝ]
          EuclideanSpace ℂ (Fin n) :=
        { toFun := fun x ↦
            { toFun := fun y ↦ (modelBracket K (ofEuclidean x) (ofEuclidean y)).toEuclidean
              map_add' := fun y₁ y₂ ↦ by
                refine embedE_inj ?_
                rw [embedE_modelBracket, embedE_add, brW_add_right,
                  ← embedE_modelBracket, ← embedE_modelBracket, ← embedE_add]
              map_smul' := fun c y ↦ by
                refine embedE_inj ?_
                rw [embedE_modelBracket, embedE_smul, brW_smul_right,
                  ← embedE_modelBracket, ← embedE_smul]; rfl }
          map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ by
            refine embedE_inj ?_
            change embedE (modelBracket K (ofEuclidean (x₁ + x₂))
                (ofEuclidean y)).toEuclidean =
              embedE ((modelBracket K (ofEuclidean x₁) (ofEuclidean y)).toEuclidean +
                (modelBracket K (ofEuclidean x₂) (ofEuclidean y)).toEuclidean)
            rw [embedE_modelBracket, embedE_add, brW_add_left,
              ← embedE_modelBracket, ← embedE_modelBracket, ← embedE_add]
          map_smul' := fun c x ↦ LinearMap.ext fun y ↦ by
            refine embedE_inj ?_
            change embedE (modelBracket K (ofEuclidean (c • x))
                (ofEuclidean y)).toEuclidean =
              embedE (c • (modelBracket K (ofEuclidean x) (ofEuclidean y)).toEuclidean)
            rw [embedE_modelBracket, embedE_smul, brW_smul_left,
              ← embedE_modelBracket, ← embedE_smul] }
      exact PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional B }

/-- Inner product Lie algebra structure over `ℝ` on `HermitianLieModel K`. -/
instance instInnerProductLieAlgebra : InnerProductLieAlgebra ℝ (HermitianLieModel K) :=
  let instC : InnerProductSpace ℂ (EuclideanSpace ℂ (Fin n)) := inferInstance
  let instR : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal
  { toNormedSpace := instR.toNormedSpace
    toInner := instR.toInner
    norm_sq_eq_re_inner := instR.norm_sq_eq_re_inner
    conj_inner_symm := instR.conj_inner_symm
    add_left := instR.add_left
    smul_left := instR.smul_left
    lie_smul := fun c x y ↦ by
      refine embedE_inj ?_
      change embedE (modelBracket K (ofEuclidean x.toEuclidean)
          (ofEuclidean (c • y.toEuclidean))).toEuclidean = _
      rw [embedE_modelBracket, embedE_smul, brW_smul_right,
        ← embedE_modelBracket_apply, ← embedE_smul]; rfl }

/-- Equivalence between `HermitianLieModel K` and `EuclideanSpace ℂ (Fin n)`. -/
def euclideanEquiv (K : HermitianLieConstants n) :
    HermitianLieModel K ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal
  ({ toFun := toEuclidean, invFun := ofEuclidean, left_inv := fun _ ↦ rfl,
     right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    HermitianLieModel K ≃ₗ[ℝ] EuclideanSpace ℂ (Fin n)).isometryOfInner fun _ _ ↦ rfl

/-- Finite-dimensionality of `HermitianLieModel K` over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (HermitianLieModel K) :=
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal
  (euclideanEquiv K).symm.toLinearEquiv.finiteDimensional

/-- The real dimension of `HermitianLieModel K` is `2 * n`. -/
theorem finrank_eq_two_mul : Module.finrank ℝ (HermitianLieModel K) = 2 * n := by
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal
  have h1 : Module.finrank ℝ (HermitianLieModel K) =
      Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) :=
    (euclideanEquiv K).toLinearEquiv.finrank_eq
  have h2 : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
    have hmul : Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) =
        Module.finrank ℝ ℂ * Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) :=
      (Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n))).symm
    rw [hmul, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  exact h1.trans h2

@[simp, grind =]
theorem toEuclidean_zero (i : Fin n) : (0 : HermitianLieModel K).toEuclidean i = 0 := rfl

@[simp, grind =]
theorem toEuclidean_add (x y : HermitianLieModel K) (i : Fin n) :
    (x + y).toEuclidean i = x.toEuclidean i + y.toEuclidean i := rfl

@[simp, grind =]
theorem toEuclidean_neg (x : HermitianLieModel K) (i : Fin n) :
    (-x).toEuclidean i = -x.toEuclidean i := rfl

@[simp, grind =]
theorem toEuclidean_smul (c : ℝ) (x : HermitianLieModel K) (i : Fin n) :
    (c • x).toEuclidean i = (c : ℂ) * x.toEuclidean i := rfl

/-- Real inner product formula on `HermitianLieModel K`:
`⟪x, y⟫_ℝ = ∑ i, (y i * star (x i)).re`. -/
theorem inner_eq_sum (x y : HermitianLieModel K) :
    ⟪x, y⟫_ℝ = ∑ i : Fin n, (y.toEuclidean i * star (x.toEuclidean i)).re := by
  change (∑ i : Fin n, y.toEuclidean i * star (x.toEuclidean i)).re = _
  exact Complex.re_sum _ _

/-- Coordinate formula for the Lie bracket on `HermitianLieModel K`. -/
@[simp, grind =]
theorem toEuclidean_lie (x y : HermitianLieModel K) (k : Fin n) :
    (⁅x, y⁆ : HermitianLieModel K).toEuclidean k =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ∑ a : Fin n, ∑ b : Fin n,
          (K.C k a b * x.toEuclidean a * y.toEuclidean b +
            star (K.D a k b) * x.toEuclidean a * star (y.toEuclidean b) -
            star (K.D b k a) * star (x.toEuclidean a) * y.toEuclidean b) := rfl

/-- Multiplication by `i` on `HermitianLieModel K`. -/
def mulI (x : HermitianLieModel K) : HermitianLieModel K :=
  ofEuclidean ((Complex.I : ℂ) • x.toEuclidean)

@[simp, grind =]
theorem toEuclidean_mulI (x : HermitianLieModel K) (i : Fin n) :
    (mulI x).toEuclidean i = Complex.I * x.toEuclidean i := rfl

private lemma embedE_mulI (x : HermitianLieModel K) :
    embedE (mulI x).toEuclidean =
      (Complex.I • (embedE x.toEuclidean).1, (-Complex.I) • (embedE x.toEuclidean).2) := by
  ext k
  · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.I * x.toEuclidean k) =
      Complex.I * (((1 / Real.sqrt 2 : ℝ) : ℂ) * x.toEuclidean k)
    ring
  · change ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (Complex.I * x.toEuclidean k) =
      (-Complex.I) * (((1 / Real.sqrt 2 : ℝ) : ℂ) * star (x.toEuclidean k))
    rw [star_mul, Complex.star_def, Complex.conj_I]; ring

private lemma mulI_integrable (x y : HermitianLieModel K) :
    ⁅mulI x, mulI y⁆ - ⁅x, y⁆ - mulI ⁅mulI x, y⁆ - mulI ⁅x, mulI y⁆ = 0 := by
  refine ext fun k ↦ ?_
  have hinj :
      embedE (⁅mulI x, mulI y⁆ - ⁅x, y⁆ - mulI ⁅mulI x, y⁆ - mulI ⁅x, mulI y⁆).toEuclidean =
        embedE 0 := by
    have hbr (u v : HermitianLieModel K) :
        embedE (⁅u, v⁆ : HermitianLieModel K).toEuclidean =
          brW K (embedE u.toEuclidean) (embedE v.toEuclidean) :=
      embedE_modelBracket_apply K u v
    have hsub :
        (⁅mulI x, mulI y⁆ - ⁅x, y⁆ - mulI ⁅mulI x, y⁆ - mulI ⁅x, mulI y⁆).toEuclidean =
          (⁅mulI x, mulI y⁆ : HermitianLieModel K).toEuclidean -
            (⁅x, y⁆ : HermitianLieModel K).toEuclidean -
            (mulI ⁅mulI x, y⁆).toEuclidean - (mulI ⁅x, mulI y⁆).toEuclidean := rfl
    rw [hsub, embedE_sub, embedE_sub, embedE_sub, hbr (mulI x) (mulI y), hbr x y,
      embedE_mulI ⁅mulI x, y⁆, embedE_mulI ⁅x, mulI y⁆, hbr (mulI x) y, hbr x (mulI y),
      embedE_mulI x, embedE_mulI y]
    ext j
    · simp only [Prod.fst_sub, brW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        embedE, PiLp.zero_apply, mul_zero]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      ring_nf; rw [Complex.I_sq]; ring
    · simp only [Prod.snd_sub, brW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        embedE, PiLp.zero_apply, star_zero, mul_zero]
      simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
      ring_nf; rw [Complex.I_sq]; ring
  have h0 := congrArg (fun p ↦ p.1 k) hinj
  have hne : ((1 / Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, div_eq_zero_iff]; norm_num
  have h0' : ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (⁅mulI x, mulI y⁆ - ⁅x, y⁆ - mulI ⁅mulI x, y⁆ - mulI ⁅x, mulI y⁆).toEuclidean k = 0 := by
    simpa [embedE] using h0
  exact (mul_eq_zero.mp h0').resolve_left hne

/-- The canonical integrable orthogonal complex structure `x ↦ i • x` on `HermitianLieModel K`. -/
def hermitianStructure (K : HermitianLieConstants n) :
    HermitianStructure (HermitianLieModel K) where
  toLinearMap :=
    { toFun := mulI
      map_add' := fun x y ↦ ext fun i ↦ by simp [mul_add]
      map_smul' := fun c x ↦ ext fun i ↦ by simp [mul_left_comm] }
  square_neg := LinearMap.ext fun x ↦ ext fun i ↦ by
    change (mulI (mulI x)).toEuclidean i = (-x).toEuclidean i
    simp only [toEuclidean_mulI, ← mul_assoc, Complex.I_mul_I, neg_one_mul, toEuclidean_neg]
  integrable := fun x y ↦ by rw [nijenhuis_apply]; exact mulI_integrable x y
  orthogonal := fun x y ↦ by
    change ⟪mulI x, mulI y⟫_ℝ = ⟪x, y⟫_ℝ
    simp only [inner_eq_sum, toEuclidean_mulI, star_mul, Complex.star_def, Complex.conj_I]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
    have hmul : Complex.I * y.toEuclidean i * ((starRingEnd ℂ) (x.toEuclidean i) * -Complex.I) =
        (Complex.I * -Complex.I) * (y.toEuclidean i * (starRingEnd ℂ) (x.toEuclidean i)) := by
      ring
    rw [hmul, hi, one_mul]

@[simp, grind =]
theorem hermitianStructure_apply (K : HermitianLieConstants n) (x : HermitianLieModel K) :
    hermitianStructure K x = mulI x := rfl

/-- Real basis vector `e_{2i}` of `HermitianLieModel K`. -/
def stdBasisReal (i : Fin n) : HermitianLieModel K :=
  ofEuclidean (EuclideanSpace.single i (1 : ℂ))

/-- Imaginary basis vector `e_{2i+1} = J e_{2i}` of `HermitianLieModel K`. -/
def stdBasisImag (i : Fin n) : HermitianLieModel K :=
  ofEuclidean (EuclideanSpace.single i (Complex.I : ℂ))

private lemma stdBasisReal_toEuclidean (i k : Fin n) :
    (stdBasisReal i : HermitianLieModel K).toEuclidean k = if k = i then 1 else 0 := by
  simp [stdBasisReal, ofEuclidean, toEuclidean, PiLp.single_apply]

private lemma stdBasisImag_toEuclidean (i k : Fin n) :
    (stdBasisImag i : HermitianLieModel K).toEuclidean k = if k = i then Complex.I else 0 := by
  simp [stdBasisImag, ofEuclidean, toEuclidean, PiLp.single_apply]

private lemma hermitianStructure_stdBasisReal (i : Fin n) :
    hermitianStructure K (stdBasisReal i) = stdBasisImag i := by
  ext k
  rw [hermitianStructure_apply, toEuclidean_mulI, stdBasisReal_toEuclidean,
    stdBasisImag_toEuclidean]
  split_ifs <;> simp

private lemma hermitianStructure_stdBasisImag (i : Fin n) :
    hermitianStructure K (stdBasisImag i) = -stdBasisReal i := by
  rw [← hermitianStructure_stdBasisReal, (hermitianStructure K).apply_apply]

private lemma inner_stdBasisReal_stdBasisReal (i j : Fin n) :
    ⟪(stdBasisReal i : HermitianLieModel K), stdBasisReal j⟫_ℝ = if i = j then 1 else 0 := by
  rw [inner_eq_sum, Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
  · by_cases hij : i = j <;> simp [stdBasisReal_toEuclidean, hij]
  · intro k _ hki; simp [stdBasisReal_toEuclidean, hki]

private lemma inner_stdBasisReal_stdBasisImag (i j : Fin n) :
    ⟪(stdBasisReal i : HermitianLieModel K), stdBasisImag j⟫_ℝ = 0 := by
  rw [inner_eq_sum]
  exact Finset.sum_eq_zero fun k _ ↦ by
    simp only [stdBasisReal_toEuclidean, stdBasisImag_toEuclidean]; split_ifs <;> simp

private lemma inner_stdBasisImag_stdBasisReal (i j : Fin n) :
    ⟪(stdBasisImag i : HermitianLieModel K), stdBasisReal j⟫_ℝ = 0 := by
  rw [real_inner_comm]; exact inner_stdBasisReal_stdBasisImag j i

private lemma inner_stdBasisImag_stdBasisImag (i j : Fin n) :
    ⟪(stdBasisImag i : HermitianLieModel K), stdBasisImag j⟫_ℝ = if i = j then 1 else 0 := by
  rw [← hermitianStructure_stdBasisReal, ← hermitianStructure_stdBasisReal,
    (hermitianStructure K).inner_apply_apply, inner_stdBasisReal_stdBasisReal]

/-- The `i`-th standard `(1, 0)`-frame vector `(1 / √2)(1 ⊗ e_{2i} - I ⊗ e_{2i+1})` on
`HermitianLieModel K`. -/
def stdFrameVec (K : HermitianLieConstants n) (i : Fin n) :
    ℂ ⊗[ℝ] HermitianLieModel K :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) •
    ((1 : ℂ) ⊗ₜ[ℝ] stdBasisReal i - Complex.I ⊗ₜ[ℝ] stdBasisImag i)

private lemma stdFrameVec_mem_hol (i : Fin n) :
    stdFrameVec K i ∈ (hermitianStructure K).holSubalgebra := by
  rw [(hermitianStructure K).mem_holSubalgebra_iff, stdFrameVec, map_smul, map_sub,
    LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
  change ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      ((1 : ℂ) ⊗ₜ[ℝ] (hermitianStructure K (stdBasisReal i)) -
        Complex.I ⊗ₜ[ℝ] (hermitianStructure K (stdBasisImag i))) = _
  rw [hermitianStructure_stdBasisReal, hermitianStructure_stdBasisImag, TensorProduct.tmul_neg,
    sub_neg_eq_add, smul_comm Complex.I ((1 / Real.sqrt 2 : ℝ) : ℂ)]
  congr 1
  rw [smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul,
    mul_one, Complex.I_mul_I, show (-1 : ℂ) ⊗ₜ[ℝ] stdBasisImag i =
      -((1 : ℂ) ⊗ₜ[ℝ] stdBasisImag i) from TensorProduct.neg_tmul _ _,
    sub_neg_eq_add, add_comm]

private lemma complexMetric_stdFrameVec_bar (i j : Fin n) :
    complexMetric (HermitianLieModel K) (stdFrameVec K i)
      (TauCeti.tmulConj (HermitianLieModel K) (stdFrameVec K j)) =
      if i = j then 1 else 0 := by
  simp only [stdFrameVec, map_smulₛₗ, Complex.conj_ofReal, map_sub, TauCeti.tmulConj_tmul,
    map_one, Complex.conj_I, LinearMap.smul_apply, LinearMap.sub_apply,
    complexMetric_tmul, inner_stdBasisReal_stdBasisReal, inner_stdBasisReal_stdBasisImag,
    inner_stdBasisImag_stdBasisReal, inner_stdBasisImag_stdBasisImag,
    RingHom.id_apply, smul_eq_mul]
  have hs := invSqrt2_mul_self
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
      sub_zero, mul_neg, sub_neg_eq_add, zero_add]
    rw [Complex.I_mul_I]
    linear_combination 2 * hs
  · simp [hij]

private lemma span_stdFrameVec_eq_hol :
    Submodule.span ℂ (Set.range (stdFrameVec K)) =
      (hermitianStructure K).holSubalgebra.toSubmodule := by
  refine le_antisymm (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ hi ▸ stdFrameVec_mem_hol i) ?_
  intro u hu
  rw [← TauCeti.one_tmul_realPart_add_I_tmul_imaginaryPart _ u]
  have hu' := ((hermitianStructure K).mem_holSubalgebra_iff).mp hu
  have him : TauCeti.imaginaryPart (HermitianLieModel K) u =
      -(hermitianStructure K (TauCeti.realPart (HermitianLieModel K) u)) := by
    have hre := congrArg (TauCeti.realPart (HermitianLieModel K)) hu'
    have hbase := TauCeti.realPart_baseChange (hermitianStructure K).toLinearMap u
    simp only [TauCeti.realPart_smul, Complex.I_re, Complex.I_im, zero_smul, one_smul,
      zero_sub] at hre
    rw [hbase] at hre
    exact neg_eq_iff_eq_neg.mp hre.symm
  rw [him, TensorProduct.tmul_neg, ← sub_eq_add_neg]
  set x := TauCeti.realPart (HermitianLieModel K) u
  have hcoord (y : HermitianLieModel K) : y = ∑ i : Fin n,
      ((y.toEuclidean i).re • stdBasisReal i + (y.toEuclidean i).im • stdBasisImag i) := by
    refine ext fun k ↦ ?_
    have hsum : ∀ (s : Finset (Fin n)) (f : Fin n → HermitianLieModel K),
        (∑ i ∈ s, f i).toEuclidean k = ∑ i ∈ s, (f i).toEuclidean k := by
      classical
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, toEuclidean_add, ih, Finset.sum_insert ha]
    rw [hsum, Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ k)).elim)]
    · rw [toEuclidean_add, toEuclidean_smul, toEuclidean_smul, stdBasisReal_toEuclidean,
        stdBasisImag_toEuclidean]
      simp only [↓reduceIte, mul_one]
      exact (Complex.re_add_im (y.toEuclidean k)).symm
    · intro i _ hik
      rw [toEuclidean_add, toEuclidean_smul, toEuclidean_smul, stdBasisReal_toEuclidean,
        stdBasisImag_toEuclidean]
      simp [Ne.symm hik]
  have hgen (y : HermitianLieModel K) :
      (1 : ℂ) ⊗ₜ[ℝ] y - Complex.I ⊗ₜ[ℝ] (hermitianStructure K y) =
        ∑ i : Fin n, (((y.toEuclidean i).re : ℂ) + Complex.I * (y.toEuclidean i).im) •
          ((1 : ℂ) ⊗ₜ[ℝ] stdBasisReal i - Complex.I ⊗ₜ[ℝ] stdBasisImag i) := by
    conv_lhs => rw [hcoord y]
    simp only [TensorProduct.tmul_sum, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    set a : ℝ := (y.toEuclidean i).re
    set b : ℝ := (y.toEuclidean i).im
    have h1 : (1 : ℂ) ⊗ₜ[ℝ] (a • (stdBasisReal i : HermitianLieModel K)) =
        (a : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (stdBasisReal i : HermitianLieModel K)) := by
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ a, Complex.coe_algebraMap]
    have h2 : (1 : ℂ) ⊗ₜ[ℝ] (b • (stdBasisImag i : HermitianLieModel K)) =
        (b : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (stdBasisImag i : HermitianLieModel K)) := by
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ b, Complex.coe_algebraMap]
    have h3 : Complex.I ⊗ₜ[ℝ] (a • (stdBasisImag i : HermitianLieModel K)) =
        (a : ℂ) • (Complex.I ⊗ₜ[ℝ] (stdBasisImag i : HermitianLieModel K)) := by
      rw [TensorProduct.tmul_smul, ← IsScalarTower.algebraMap_smul ℂ a, Complex.coe_algebraMap]
    have h4 : Complex.I ⊗ₜ[ℝ] (b • (stdBasisReal i : HermitianLieModel K)) =
        ((b : ℂ) * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] (stdBasisReal i : HermitianLieModel K)) := by
      calc Complex.I ⊗ₜ[ℝ] (b • (stdBasisReal i : HermitianLieModel K))
          = (b • Complex.I) ⊗ₜ[ℝ] (stdBasisReal i : HermitianLieModel K) :=
              (TensorProduct.smul_tmul _ _ _).symm
        _ = (((b : ℂ) * Complex.I) • (1 : ℂ)) ⊗ₜ[ℝ] (stdBasisReal i : HermitianLieModel K) := by
              rw [Complex.real_smul, smul_eq_mul, mul_one]
        _ = ((b : ℂ) * Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] (stdBasisReal i : HermitianLieModel K)) :=
              TensorProduct.smul_tmul' _ _ _
    have h5 :
        (Complex.I * (b : ℂ)) • (Complex.I ⊗ₜ[ℝ] (stdBasisImag i : HermitianLieModel K)) =
          -(b : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (stdBasisImag i : HermitianLieModel K)) := by
      calc (Complex.I * (b : ℂ)) • (Complex.I ⊗ₜ[ℝ] (stdBasisImag i : HermitianLieModel K))
          = (Complex.I * (b : ℂ)) •
              ((Complex.I • (1 : ℂ)) ⊗ₜ[ℝ] (stdBasisImag i : HermitianLieModel K)) := by
              rw [smul_eq_mul, mul_one]
        _ = ((Complex.I * (b : ℂ)) * Complex.I) •
              ((1 : ℂ) ⊗ₜ[ℝ] (stdBasisImag i : HermitianLieModel K)) := by
              rw [TensorProduct.smul_tmul', smul_smul, ← TensorProduct.smul_tmul']
        _ = -(b : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] (stdBasisImag i : HermitianLieModel K)) := by
              rw [show (Complex.I * (b : ℂ)) * Complex.I = -(b : ℂ) by
                linear_combination (norm := ring) (b : ℂ) * Complex.I_mul_I, neg_smul]
    simp only [TensorProduct.tmul_add, map_add, map_smul, hermitianStructure_stdBasisReal,
      hermitianStructure_stdBasisImag]
    rw [smul_neg, TensorProduct.tmul_neg, h1, h2, h3, h4, smul_sub, add_smul, add_smul, h5,
      show Complex.I * (b : ℂ) = (b : ℂ) * Complex.I by ring, neg_smul]
    abel
  rw [hgen x]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hmem : ((1 : ℂ) ⊗ₜ[ℝ] stdBasisReal i - Complex.I ⊗ₜ[ℝ] stdBasisImag i) =
      ((Real.sqrt 2 : ℝ) : ℂ) • stdFrameVec K i := by
    rw [stdFrameVec, smul_smul, ← Complex.ofReal_mul, mul_one_div_cancel (by positivity),
      Complex.ofReal_one, one_smul]
  rw [hmem, smul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- The canonical unitary `(1, 0)`-frame `e_i = (1 / √2)(1 ⊗ e_{2i} - I ⊗ e_{2i+1})` on
`HermitianLieModel K`. -/
def stdFrame (K : HermitianLieConstants n) : (hermitianStructure K).UnitaryFrame n where
  vec := stdFrameVec K
  mem_hol := fun i ↦ by exact stdFrameVec_mem_hol i
  orthonormal := fun i j ↦ by exact complexMetric_stdFrameVec_bar i j
  span_eq := by exact span_stdFrameVec_eq_hol

private lemma stdFrame_apply (K : HermitianLieConstants n) (i : Fin n) :
    (stdFrame K) i = ((1 / Real.sqrt 2 : ℝ) : ℂ) •
      ((1 : ℂ) ⊗ₜ[ℝ] stdBasisReal i - Complex.I ⊗ₜ[ℝ] stdBasisImag i) := rfl

private lemma lie_stdBasisReal_stdBasisReal (K : HermitianLieConstants n) (i k r : Fin n) :
    (⁅(stdBasisReal i : HermitianLieModel K),
      (stdBasisReal k : HermitianLieModel K)⁆).toEuclidean r =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (K.C r i k + star (K.D i r k) - star (K.D k r i)) := by
  rw [toEuclidean_lie]; congr 1
  rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
  · rw [Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ k)).elim)]
    · simp [stdBasisReal_toEuclidean]
    · intro b _ hbk; simp [stdBasisReal_toEuclidean, hbk]
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [stdBasisReal_toEuclidean, hai]

private lemma lie_stdBasisReal_stdBasisImag (K : HermitianLieConstants n) (i k r : Fin n) :
    (⁅(stdBasisReal i : HermitianLieModel K),
      (stdBasisImag k : HermitianLieModel K)⁆).toEuclidean r =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (Complex.I * K.C r i k - Complex.I * star (K.D i r k) - Complex.I * star (K.D k r i)) := by
  rw [toEuclidean_lie]; congr 1
  rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
  · rw [Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ k)).elim)]
    · simp only [stdBasisReal_toEuclidean, stdBasisImag_toEuclidean, ↓reduceIte,
        Complex.star_def, Complex.conj_I, star_one]; ring
    · intro b _ hbk; simp [stdBasisImag_toEuclidean, hbk]
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [stdBasisReal_toEuclidean, hai]

private lemma lie_stdBasisImag_stdBasisReal (K : HermitianLieConstants n) (i k r : Fin n) :
    (⁅(stdBasisImag i : HermitianLieModel K),
      (stdBasisReal k : HermitianLieModel K)⁆).toEuclidean r =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) *
        (Complex.I * K.C r i k + Complex.I * star (K.D i r k) + Complex.I * star (K.D k r i)) := by
  rw [← lie_skew (stdBasisImag i : HermitianLieModel K) (stdBasisReal k), toEuclidean_neg,
    lie_stdBasisReal_stdBasisImag K k i r, K.C_skew r k i]; ring

private lemma lie_stdBasisImag_stdBasisImag (K : HermitianLieConstants n) (i k r : Fin n) :
    (⁅(stdBasisImag i : HermitianLieModel K),
      (stdBasisImag k : HermitianLieModel K)⁆).toEuclidean r =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * (-K.C r i k + star (K.D i r k) - star (K.D k r i)) := by
  rw [toEuclidean_lie]; congr 1
  rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
  · rw [Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ k)).elim)]
    · simp only [stdBasisImag_toEuclidean, ↓reduceIte]
      rw [show star Complex.I = -Complex.I by rw [Complex.star_def, Complex.conj_I]]
      have hII : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (norm := ring)
        (K.C r i k - star (K.D i r k) + star (K.D k r i)) * hII
    · intro b _ hbk; simp [stdBasisImag_toEuclidean, hbk]
  · intro a _ hai; exact Finset.sum_eq_zero fun b _ ↦ by simp [stdBasisImag_toEuclidean, hai]

private lemma stdFrame_eq_tmul (K : HermitianLieConstants n) (m : Fin n) :
    (stdFrame K) m =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ⊗ₜ[ℝ] stdBasisReal m -
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) ⊗ₜ[ℝ] stdBasisImag m := by
  rw [stdFrame_apply, smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
    smul_eq_mul, smul_eq_mul, mul_one]

private lemma inner_stdBasisReal_eq_re (x : HermitianLieModel K) (j : Fin n) :
    ⟪x, stdBasisReal j⟫_ℝ = (x.toEuclidean j).re := by
  rw [inner_eq_sum, Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ j)).elim)]
  · simp [stdBasisReal_toEuclidean]
  · intro i _ hij; simp [stdBasisReal_toEuclidean, hij]

private lemma inner_stdBasisImag_eq_im (x : HermitianLieModel K) (j : Fin n) :
    ⟪x, stdBasisImag j⟫_ℝ = (x.toEuclidean j).im := by
  rw [inner_eq_sum, Finset.sum_eq_single j _ (fun h ↦ (h (Finset.mem_univ j)).elim)]
  · simp [stdBasisImag_toEuclidean]
  · intro i _ hij; simp [stdBasisImag_toEuclidean, hij]

private lemma inner_lie_stdFrameVec (x : HermitianLieModel K) (j : Fin n) :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (⟪x, stdBasisReal j⟫_ℝ + Complex.I * ⟪x, stdBasisImag j⟫_ℝ) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * x.toEuclidean j := by
  rw [inner_stdBasisReal_eq_re, inner_stdBasisImag_eq_im,
    show ((x.toEuclidean j).re : ℂ) + Complex.I * ((x.toEuclidean j).im : ℂ) =
      x.toEuclidean j by rw [mul_comm Complex.I, Complex.re_add_im]]

private lemma inner_lie_stdFrameVec_bar (x : HermitianLieModel K) (j : Fin n) :
    ((1 / Real.sqrt 2 : ℝ) : ℂ) *
      (⟪x, stdBasisReal j⟫_ℝ - Complex.I * ⟪x, stdBasisImag j⟫_ℝ) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (x.toEuclidean j) := by
  rw [inner_stdBasisReal_eq_re, inner_stdBasisImag_eq_im]
  congr 1; apply Complex.ext <;> simp

private lemma complexMetric_tmul_stdFrameVec_bar (z : ℂ) (x : HermitianLieModel K) (j : Fin n) :
    complexMetric (HermitianLieModel K) (z ⊗ₜ[ℝ] x)
      ((stdFrame K).bar j) = z * ((1 / Real.sqrt 2 : ℝ) : ℂ) * x.toEuclidean j := by
  rw [HermitianStructure.UnitaryFrame.bar_def, stdFrame_apply]
  simp only [map_smulₛₗ, Complex.conj_ofReal, map_sub, TauCeti.tmulConj_tmul,
    map_one, Complex.conj_I, complexMetric_tmul, RingHom.id_apply, smul_eq_mul]
  rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) * (z * 1 * (⟪x, stdBasisReal j⟫_ℝ : ℂ) -
        z * -Complex.I * (⟪x, stdBasisImag j⟫_ℝ : ℂ)) =
      z * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((⟪x, stdBasisReal j⟫_ℝ : ℂ) + Complex.I * (⟪x, stdBasisImag j⟫_ℝ : ℂ))) by ring,
    inner_lie_stdFrameVec]
  ring

private lemma complexMetric_tmul_stdFrameVec (z : ℂ) (x : HermitianLieModel K) (j : Fin n) :
    complexMetric (HermitianLieModel K) (z ⊗ₜ[ℝ] x)
      ((stdFrame K) j) = z * ((1 / Real.sqrt 2 : ℝ) : ℂ) * star (x.toEuclidean j) := by
  rw [stdFrame_apply]
  simp only [map_smul, map_sub, complexMetric_tmul, smul_eq_mul]
  rw [show ((1 / Real.sqrt 2 : ℝ) : ℂ) * (z * 1 * (⟪x, stdBasisReal j⟫_ℝ : ℂ) -
        z * Complex.I * (⟪x, stdBasisImag j⟫_ℝ : ℂ)) =
      z * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
        ((⟪x, stdBasisReal j⟫_ℝ : ℂ) - Complex.I * (⟪x, stdBasisImag j⟫_ℝ : ℂ))) by ring,
    inner_lie_stdFrameVec_bar]
  ring

/-- **Universal realization of `structC`**: the standard unitary frame on `HermitianLieModel K`
has `(1, 0)` structure constants equal to `K.C`. -/
@[simp, grind =]
theorem structC_stdFrame (K : HermitianLieConstants n) (j i k : Fin n) :
    (stdFrame K).structC j i k = K.C j i k := by
  rw [HermitianStructure.UnitaryFrame.structC_def, stdFrame_eq_tmul K i, stdFrame_eq_tmul K k,
    sub_lie (L := ℂ ⊗[ℝ] HermitianLieModel K) (M := ℂ ⊗[ℝ] HermitianLieModel K),
    lie_sub (L := ℂ ⊗[ℝ] HermitianLieModel K) (M := ℂ ⊗[ℝ] HermitianLieModel K),
    lie_sub (L := ℂ ⊗[ℝ] HermitianLieModel K) (M := ℂ ⊗[ℝ] HermitianLieModel K),
    LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul]
  simp only [map_sub, LinearMap.sub_apply, complexMetric_tmul_stdFrameVec_bar]
  rw [lie_stdBasisReal_stdBasisReal K i k j, lie_stdBasisReal_stdBasisImag K i k j,
    lie_stdBasisImag_stdBasisReal K i k j, lie_stdBasisImag_stdBasisImag K i k j]
  ring_nf
  rw [Complex.I_sq, invSqrt2_pow_four]
  ring

/-- **Universal realization of `structD`**: the standard unitary frame on `HermitianLieModel K`
has mixed structure constants equal to `K.D`. -/
@[simp, grind =]
theorem structD_stdFrame (K : HermitianLieConstants n) (j i k : Fin n) :
    (stdFrame K).structD j i k = K.D j i k := by
  rw [HermitianStructure.UnitaryFrame.structD_def]
  have hbar (m : Fin n) : (stdFrame K).bar m =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) ⊗ₜ[ℝ] stdBasisReal m +
        (((1 / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) ⊗ₜ[ℝ] stdBasisImag m := by
    rw [HermitianStructure.UnitaryFrame.bar_def, stdFrame_eq_tmul K m, map_sub,
      TauCeti.tmulConj_tmul, TauCeti.tmulConj_tmul, Complex.conj_ofReal, map_mul,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, TensorProduct.neg_tmul, sub_neg_eq_add]
  rw [hbar j, stdFrame_eq_tmul K k,
    add_lie (L := ℂ ⊗[ℝ] HermitianLieModel K) (M := ℂ ⊗[ℝ] HermitianLieModel K),
    lie_sub (L := ℂ ⊗[ℝ] HermitianLieModel K) (M := ℂ ⊗[ℝ] HermitianLieModel K),
    lie_sub (L := ℂ ⊗[ℝ] HermitianLieModel K) (M := ℂ ⊗[ℝ] HermitianLieModel K),
    LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
    LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul]
  simp only [map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply,
    complexMetric_tmul_stdFrameVec]
  have h00 := congrArg star (lie_stdBasisReal_stdBasisReal K j k i)
  have h01 := congrArg star (lie_stdBasisReal_stdBasisImag K j k i)
  have h10 := congrArg star (lie_stdBasisImag_stdBasisReal K j k i)
  have h11 := congrArg star (lie_stdBasisImag_stdBasisImag K j k i)
  have hstarI : star Complex.I = -Complex.I := by rw [Complex.star_def, Complex.conj_I]
  have hconj_s : star (((1 / Real.sqrt 2 : ℝ) : ℂ)) = ((1 / Real.sqrt 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  simp only [star_sub, star_add, star_mul, star_neg, star_star, hstarI, hconj_s] at h00 h01 h10 h11
  rw [h00, h01, h10, h11]
  ring_nf
  rw [Complex.I_sq, invSqrt2_pow_four]
  ring

/-- The standard unitary frame on `HermitianLieModel K` extracts the original constants `K`. -/
@[simp, grind =]
theorem toHermitianLieConstants_stdFrame (K : HermitianLieConstants n) :
    (stdFrame K).toHermitianLieConstants = K := by
  ext j i k <;> simp

/-- Unimodularity of `HermitianLieModel K` is equivalent to `∑ r, (K.C r r i + K.D r r i) = 0`
for every `i : Fin n`. -/
theorem isUnimodular_iff (K : HermitianLieConstants n) :
    IsUnimodular ℝ (HermitianLieModel K) ↔
      ∀ i : Fin n, ∑ r : Fin n, (K.C r r i + K.D r r i) = 0 := by
  simpa only [structC_stdFrame, structD_stdFrame] using
    (stdFrame K).isUnimodular_iff_sum_structC_add_structD

/-- `HermitianLieModel K` is abelian if and only if both `K.C` and `K.D` vanish identically. -/
theorem isLieAbelian_iff (K : HermitianLieConstants n) :
    IsLieAbelian (HermitianLieModel K) ↔ (∀ j i k, K.C j i k = 0) ∧ (∀ j i k, K.D j i k = 0) := by
  simpa only [structC_stdFrame, structD_stdFrame] using
    (stdFrame K).isLieAbelian_iff_structC_structD_eq_zero

end Core

end HermitianLieModel

end LieAlgebra
