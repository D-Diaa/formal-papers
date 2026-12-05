module

public import PaperLib.Algebra.Jordan.EuclideanSpectral.RankTrace
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Tactic.Positivity

/-!
# Simultaneous Diagonalization, Diagonal Maps, Jordan Frames, and Concrete Models

Simultaneous diagonalization, diagonalization maps `diag` / `Diag`, ordered Jordan frame sets
`frames` / `commonFrames`, and canonical finite-dimensional Euclidean Jordan algebra models
(Faraut–Korányi, *Analysis on Symmetric Cones*, Lemma X.2.2; Baes, *Convexity and
Differentiability Properties of Spectral Functions and Spectral Mappings on Euclidean Jordan
Algebras*):

1. **Operator commutativity and simultaneous diagonalization**:
   `OperatorCommute x y := Commute (LinearMap.mulLeft ℝ x) (LinearMap.mulLeft ℝ y)` holds if and
   only if `x` and `y` are simultaneously diagonalized by a common Jordan frame
   (`operatorCommute_iff_exists_common_jordanFrame`).
2. **Diagonal extraction `diag` and diagonal reconstruction `Diag`**:
   for a Jordan frame `F : JordanFrame J r`, `diag z F : EuclideanSpace ℝ (Fin r)` has entries
   `⟪z, F.idem i⟫_ℝ` and `Diag u F := ∑ i, u.ofLp i • F.idem i`. Under `[IsCanonicalTraceInner J]`,
   we prove `diag_Diag`, `inner_Diag_eq`, `norm_Diag`, `norm_diag_le`, and `diag_mul_Diag`.
3. **Ordered frame sets `frames` and `commonFrames`**:
   `frames x` consists of Jordan frames of length `jordanRank J` that diagonalize `x` with
   non-increasing eigenvalues (`Antitone (diag x F).ofLp`), and `commonFrames x y` consists of
   those in `frames x` that also diagonalize `y`. We prove `frames_nonempty`,
   `commonFrames_nonempty_iff : (commonFrames x y).Nonempty ↔ OperatorCommute x y`, and closure
   under linear combinations.
4. **Canonical `[Nontrivial]` models**:
   - `ℝ` (`instEuclideanJordanAlgebraReal`, `jordanRank_real : jordanRank ℝ = 1`,
     `instIsCanonicalTraceInnerReal`);
   - `DiagJordan r` (the rank-`r` commutative associative Euclidean Jordan algebra on
     `EuclideanSpace ℝ (Fin r)` with coordinatewise multiplication, satisfying
     `jordanRank (DiagJordan r) = r` and `IsCanonicalTraceInner (DiagJordan r)`).

## Main declarations

- `CommJordan.OperatorCommute`, `CommJordan.operatorCommute_iff`,
  `CommJordan.operatorCommute_iff_exists_common_jordanFrame`
- `CommJordan.diag`, `CommJordan.Diag`, `CommJordan.diag_Diag`, `CommJordan.inner_Diag_eq`,
  `CommJordan.norm_Diag`, `CommJordan.norm_diag_le`, `CommJordan.diag_mul_Diag`
- `CommJordan.frames`, `CommJordan.commonFrames`, `CommJordan.frames_nonempty`,
  `CommJordan.commonFrames_nonempty_iff`, `CommJordan.mem_commonFrames_add_smul`
- `CommJordan.instEuclideanJordanAlgebraReal`, `CommJordan.jordanRank_real`,
  `CommJordan.instIsCanonicalTraceInnerReal`
- `CommJordan.DiagJordan`, `CommJordan.DiagJordan.jordanRank_diagJordan`,
  `CommJordan.DiagJordan.instIsCanonicalTraceInnerDiagJordan`
-/

@[expose] public section

open scoped InnerProductSpace BigOperators

namespace CommJordan

/-! ### 1. Operator commutativity and simultaneous diagonalization -/

section SimultaneousDiagonalization

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- Two elements `x, y : J` *operator commute* if their left multiplication operators
`LinearMap.mulLeft ℝ x` and `LinearMap.mulLeft ℝ y` commute in `Module.End ℝ J`. -/
def OperatorCommute (x y : J) : Prop :=
  Commute (LinearMap.mulLeft ℝ x) (LinearMap.mulLeft ℝ y)

/-- Pointwise characterization of `OperatorCommute`: `x * (y * z) = y * (x * z)` for all `z`. -/
theorem operatorCommute_iff {x y : J} :
    OperatorCommute x y ↔ ∀ z : J, x * (y * z) = y * (x * z) := by
  constructor
  · intro h z
    have hz := DFunLike.congr_fun h.eq z
    simpa only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] using hz
  · intro h
    change LinearMap.mulLeft ℝ x * LinearMap.mulLeft ℝ y =
      LinearMap.mulLeft ℝ y * LinearMap.mulLeft ℝ x
    ext z
    simpa only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] using h z

/-- `OperatorCommute` is reflexive. -/
theorem OperatorCommute.refl (x : J) : OperatorCommute x x :=
  Commute.refl _

/-- `OperatorCommute` is symmetric. -/
theorem OperatorCommute.symm {x y : J} (h : OperatorCommute x y) : OperatorCommute y x :=
  Commute.symm h

/-- `OperatorCommute` is closed under addition in the second argument. -/
theorem OperatorCommute.add_right {x y₁ y₂ : J} (h₁ : OperatorCommute x y₁)
    (h₂ : OperatorCommute x y₂) : OperatorCommute x (y₁ + y₂) := by
  rw [operatorCommute_iff] at h₁ h₂ ⊢
  intro z
  rw [add_mul, mul_add, h₁ z, h₂ z, add_mul]

/-- `OperatorCommute` is closed under scalar multiplication in the second argument. -/
theorem OperatorCommute.smul_right {x y : J} (h : OperatorCommute x y) (a : ℝ) :
    OperatorCommute x (a • y) := by
  rw [operatorCommute_iff] at h ⊢
  intro z
  rw [smul_mul_assoc, mul_smul_comm, h z, smul_mul_assoc]

/-- Every element operator-commutes with `1`. -/
theorem operatorCommute_one_right (x : J) : OperatorCommute x 1 := by
  rw [operatorCommute_iff]; intro z; simp

/-- Every element operator-commutes with `0`. -/
theorem operatorCommute_zero_right (x : J) : OperatorCommute x 0 := by
  rw [operatorCommute_iff]; intro z; simp

/-- Two elements simultaneously diagonalizable in the same Jordan frame operator-commute. -/
theorem operatorCommute_of_common_jordanFrame {r : ℕ} (F : JordanFrame J r)
    (a b : Fin r → ℝ) :
    OperatorCommute (∑ i, a i • F.idem i) (∑ i, b i • F.idem i) := by
  have hL : ∀ c : Fin r → ℝ, LinearMap.mulLeft ℝ (∑ i, c i • F.idem i) =
      ∑ i, c i • LinearMap.mulLeft ℝ (F.idem i) := fun c ↦ by
    ext z; simp [Finset.sum_mul, smul_mul_assoc]
  unfold OperatorCommute
  rw [hL a, hL b]
  refine Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦ ?_
  exact ((F.commute_mulLeft_idem i j).smul_left (a i)).smul_right (b j)

/-- Helper: given pairwise orthogonal idempotents `e : Fin k → J` summing to `1`, if
`x = ∑ i, α i • e i` with `α` injective and `OperatorCommute x y`, then
`y = ∑ i, peirceProjOne ℝ (e i) y`. -/
private lemma eq_sum_peirceProjOne_of_operatorCommute {k : ℕ} {α : Fin k → ℝ} {e : Fin k → J}
    (hinj : Function.Injective α) (hidem : ∀ i, IsIdempotentElem (e i))
    (horth : Pairwise fun i j ↦ e i * e j = 0) (hsum : ∑ i, e i = 1)
    {y : J} (hcomm : OperatorCommute (∑ i, α i • e i) y) :
    y = ∑ i, peirceProjOne ℝ (e i) y := by
  have hLe_comm : ∀ i j : Fin k,
      Commute (LinearMap.mulLeft ℝ (e i)) (LinearMap.mulLeft ℝ (e j)) := fun i j ↦ by
    by_cases hij : i = j
    · subst hij; exact Commute.refl _
    · exact commute_mulLeft_of_isIdempotentElem_mul_eq_zero (hidem i) (horth hij)
  have hP1_comm : ∀ i j : Fin k,
      Commute (peirceProjOne ℝ (e i)) (LinearMap.mulLeft ℝ (e j)) := fun i j ↦ by
    rw [peirceProjOne_def]
    exact (((hLe_comm i j).mul_left (hLe_comm i j)).smul_left 2).sub_left (hLe_comm i j)
  have hPh_comm : ∀ i j : Fin k,
      Commute (peirceProjHalf ℝ (e i)) (LinearMap.mulLeft ℝ (e j)) := fun i j ↦ by
    rw [peirceProjHalf_def]
    exact ((hLe_comm i j).sub_left ((hLe_comm i j).mul_left (hLe_comm i j))).smul_left 4
  have hPh_zero : ∀ i : Fin k, peirceProjHalf ℝ (e i) y = 0 := by
    intro i
    set v := peirceProjHalf ℝ (e i) y
    have hv_hi : v ∈ peirceHalf ℝ (e i) := peirceProjHalf_mem_peirceHalf ℝ (hidem i) y
    have hP1_v : ∀ j : Fin k, peirceProjOne ℝ (e j) v = 0 := by
      intro j
      by_cases hij : i = j
      · subst hij; exact peirceProjOne_eq_zero_of_mem_peirceHalf ℝ hv_hi
      · have hmem1 : peirceProjOne ℝ (e j) v ∈ peirceOne ℝ (e j) :=
          peirceProjOne_mem_peirceOne ℝ (hidem j) v
        have hei0 : e i ∈ peirceZero ℝ (e j) := (mem_peirceZero_iff ℝ).mpr (horth (Ne.symm hij))
        have hei_zero : e i * peirceProjOne ℝ (e j) v = 0 :=
          mul_comm _ (e i) ▸
            mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ (hidem j) hmem1 hei0
        have hc := DFunLike.congr_fun (hP1_comm j i).eq v
        simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
        rw [(mem_peirceHalf_iff ℝ).mp hv_hi, map_smul, hei_zero] at hc
        exact (smul_eq_zero.mp hc).resolve_left (by rw [invOf_eq_inv]; norm_num)
    have hvj_zero_other : ∀ j : Fin k, j ≠ i → ∀ l : Fin k, l ≠ i → l ≠ j →
        e l * peirceProjHalf ℝ (e j) v = 0 := by
      intro j hji l hli hlj
      set w := peirceProjHalf ℝ (e j) v
      have hw_hi : w ∈ peirceHalf ℝ (e i) := by
        rw [mem_peirceHalf_iff]
        have hc := DFunLike.congr_fun (hPh_comm j i).eq v
        simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
        rw [← hc, (mem_peirceHalf_iff ℝ).mp hv_hi, map_smul]
      have hw_hj : w ∈ peirceHalf ℝ (e j) := peirceProjHalf_mem_peirceHalf ℝ (hidem j) v
      have heij_idem : IsIdempotentElem (e i + e j) :=
        isIdempotentElem_add_of_mul_eq_zero (hidem i) (hidem j) (horth hji.symm)
      have hw_1 : w ∈ peirceOne ℝ (e i + e j) := by
        rw [mem_peirceOne_iff, add_mul, (mem_peirceHalf_iff ℝ).mp hw_hi,
          (mem_peirceHalf_iff ℝ).mp hw_hj, invOf_eq_inv]
        module
      have hel_0 : e l ∈ peirceZero ℝ (e i + e j) := by
        rw [mem_peirceZero_iff, add_mul, horth hli.symm, horth hlj.symm, add_zero]
      exact mul_comm w (e l) ▸
        mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ heij_idem hw_1 hel_0
    have hvj_zero : ∀ j : Fin k, j ≠ i → peirceProjHalf ℝ (e j) v = 0 := by
      intro j hji
      have hcomm_ei : (∑ l, α l • e l) * (y * e i) = y * ((∑ l, α l • e l) * e i) :=
        operatorCommute_iff.mp hcomm (e i)
      have hxei : (∑ l, α l • e l) * e i = α i • e i := by
        rw [Finset.sum_mul, Finset.sum_eq_single i]
        · rw [smul_mul_assoc, (hidem i).eq]
        · intro l _ hli; rw [smul_mul_assoc, horth hli, smul_zero]
        · intro hi; exact (hi (Finset.mem_univ i)).elim
      rw [hxei, mul_smul_comm] at hcomm_ei
      let P : J →ₗ[ℝ] J := (peirceProjHalf ℝ (e j)).comp (peirceProjHalf ℝ (e i))
      have hPy_eq : P y = peirceProjHalf ℝ (e j) v := rfl
      have hP_comm_L : ∀ l : Fin k, Commute P (LinearMap.mulLeft ℝ (e l)) := fun l ↦
        (hPh_comm j l).mul_left (hPh_comm i l)
      have hP_comm_Lx : Commute P (LinearMap.mulLeft ℝ (∑ l, α l • e l)) := by
        have hLx : LinearMap.mulLeft ℝ (∑ l, α l • e l) =
            ∑ l, α l • LinearMap.mulLeft ℝ (e l) := by
          ext z; simp [Finset.sum_mul, smul_mul_assoc]
        rw [hLx]
        exact Commute.sum_right _ _ _ fun l _ ↦ (hP_comm_L l).smul_right (α l)
      have hPy_hi : P y ∈ peirceHalf ℝ (e i) := by
        rw [hPy_eq, mem_peirceHalf_iff]
        have hc' := DFunLike.congr_fun (hPh_comm j i).eq v
        simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc'
        rw [← hc', (mem_peirceHalf_iff ℝ).mp hv_hi, map_smul]
      have hPy_hj : P y ∈ peirceHalf ℝ (e j) := by
        rw [hPy_eq]; exact peirceProjHalf_mem_peirceHalf ℝ (hidem j) v
      have hP_yei : P (y * e i) = (1 / 2 : ℝ) • P y := by
        rw [mul_comm y (e i)]
        have hc := DFunLike.congr_fun (hP_comm_L i).eq y
        simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
        rw [hc, (mem_peirceHalf_iff ℝ).mp hPy_hi, invOf_eq_inv, one_div]
      have hP_xPy : (∑ l, α l • e l) * P y = ((α i + α j) / 2 : ℝ) • P y := by
        rw [Finset.sum_mul]
        have hsub : ∀ l : Fin k, l ∉ ({i, j} : Finset (Fin k)) → (α l • e l) * P y = 0 := by
          intro l hl
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
          rw [smul_mul_assoc, hPy_eq, hvj_zero_other j hji l hl.1 hl.2, smul_zero]
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin k)))
          (fun l _ hl ↦ hsub l hl), Finset.sum_pair hji.symm, smul_mul_assoc, smul_mul_assoc,
          (mem_peirceHalf_iff ℝ).mp hPy_hi, (mem_peirceHalf_iff ℝ).mp hPy_hj, invOf_eq_inv]
        module
      have happly := congrArg P hcomm_ei
      have hlhs : P ((∑ l, α l • e l) * (y * e i)) = ((α i + α j) / 4 : ℝ) • P y := by
        have hc := DFunLike.congr_fun hP_comm_Lx.eq (y * e i)
        simp only [_root_.mul_apply_eq_comp, LinearMap.mulLeft_apply] at hc
        rw [hc, hP_yei, mul_smul_comm, hP_xPy, smul_smul]
        ring_nf
      have hrhs : P (α i • (y * e i)) = (α i / 2 : ℝ) • P y := by
        rw [map_smul, hP_yei, smul_smul]; ring_nf
      rw [hlhs, hrhs] at happly
      have hdiff : ((α j - α i) / 4 : ℝ) • P y = 0 := by
        have hsub : ((α i + α j) / 4 - α i / 2 : ℝ) = (α j - α i) / 4 := by ring
        rw [← hsub, sub_smul, happly, sub_self]
      have hne : (α j - α i) / 4 ≠ 0 := by
        intro h0
        have : α j = α i := by linarith
        exact hji (hinj this)
      exact (smul_eq_zero.mp hdiff).resolve_left hne
    have hej_v0 : ∀ j : Fin k, j ≠ i → e j * v = 0 := by
      intro j hji
      have hd := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ (e j) v
      rw [hP1_v j, hvj_zero j hji, zero_add, zero_add] at hd
      rw [hd]
      exact (mem_peirceZero_iff ℝ).mp (peirceProjZero_mem_peirceZero ℝ (hidem j) v)
    have heiv : e i * v = v := by
      calc e i * v = ∑ j : Fin k, e j * v := by
            rw [Finset.sum_eq_single i]
            · intro j _ hji; exact hej_v0 j hji
            · intro hi; exact (hi (Finset.mem_univ i)).elim
        _ = (∑ j : Fin k, e j) * v := (Finset.sum_mul _ _ _).symm
        _ = 1 * v := by rw [hsum]
        _ = v := one_mul v
    exact (Submodule.disjoint_def.mp (disjoint_peirceOne_peirceHalf ℝ (e i))) v
      ((mem_peirceOne_iff ℝ).mpr heiv) hv_hi
  have heiy : ∀ i : Fin k, e i * y = peirceProjOne ℝ (e i) y := fun i ↦ by
    have hd := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ (e i) y
    rw [hPh_zero i, add_zero] at hd
    conv_lhs => rw [hd]
    rw [mul_add, (mem_peirceOne_iff ℝ).mp (peirceProjOne_mem_peirceOne ℝ (hidem i) y),
      (mem_peirceZero_iff ℝ).mp (peirceProjZero_mem_peirceZero ℝ (hidem i) y), add_zero]
  calc y = 1 * y := (one_mul y).symm
    _ = (∑ i, e i) * y := by rw [hsum]
    _ = ∑ i, e i * y := Finset.sum_mul _ _ _
    _ = ∑ i, peirceProjOne ℝ (e i) y := Finset.sum_congr rfl fun i _ ↦ heiy i

/-- Helper: for any idempotents `e, q : J`, `⟪1 - e, q⟫_ℝ = (1/2) ⟪P_{1/2}(e) q, P_{1/2}(e) q⟫_ℝ +
⟪P_0(e) q, P_0(e) q⟫_ℝ ≥ 0`. -/
private lemma inner_one_sub_idem_eq {e q : J} (he : IsIdempotentElem e) (hq : IsIdempotentElem q) :
    ⟪1 - e, q⟫_ℝ = (1 / 2 : ℝ) * ⟪peirceProjHalf ℝ e q, peirceProjHalf ℝ e q⟫_ℝ +
      ⟪peirceProjZero ℝ e q, peirceProjZero ℝ e q⟫_ℝ := by
  set q₁ := peirceProjOne ℝ e q
  set q₂ := peirceProjHalf ℝ e q
  set q₀ := peirceProjZero ℝ e q
  have hqd : q = q₁ + q₂ + q₀ := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ e q
  have hq1 : q₁ ∈ peirceOne ℝ e := peirceProjOne_mem_peirceOne ℝ he q
  have hq2 : q₂ ∈ peirceHalf ℝ e := peirceProjHalf_mem_peirceHalf ℝ he q
  have hq0 : q₀ ∈ peirceZero ℝ e := peirceProjZero_mem_peirceZero ℝ he q
  have h1eq : (1 - e) * q = (1 / 2 : ℝ) • q₂ + q₀ := by
    conv_lhs => rw [hqd]
    rw [sub_mul, one_mul, mul_add, mul_add, (mem_peirceOne_iff ℝ).mp hq1,
      (mem_peirceHalf_iff ℝ).mp hq2, invOf_eq_inv, one_div,
      (mem_peirceZero_iff ℝ).mp hq0]
    module
  have o21 : ⟪q₂, q₁⟫_ℝ = 0 :=
    real_inner_comm q₁ q₂ ▸
      (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceHalf e)) q₁ hq1 q₂ hq2
  have o01 : ⟪q₀, q₁⟫_ℝ = 0 :=
    real_inner_comm q₁ q₀ ▸
      (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceOne_peirceZero e)) q₁ hq1 q₀ hq0
  have o20 : ⟪q₂, q₀⟫_ℝ = 0 :=
    real_inner_comm q₀ q₂ ▸
      (Submodule.isOrtho_iff_inner_eq.mp (isOrtho_peirceZero_peirceHalf e)) q₀ hq0 q₂ hq2
  have o02 : ⟪q₀, q₂⟫_ℝ = 0 := by rw [real_inner_comm, o20]
  calc ⟪1 - e, q⟫_ℝ = ⟪1 - e, q * q⟫_ℝ := by rw [hq.eq]
    _ = ⟪(1 - e) * q, q⟫_ℝ := (EuclideanJordanAlgebra.inner_mul_left _ _ _).symm
    _ = ⟪(1 / 2 : ℝ) • q₂ + q₀, q₁ + q₂ + q₀⟫_ℝ := by rw [h1eq, ← hqd]
    _ = (1 / 2 : ℝ) * ⟪q₂, q₂⟫_ℝ + ⟪q₀, q₀⟫_ℝ := by
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, o21, o01, o20, o02]
        ring

/-- Helper: if `e` is an idempotent and `c ∈ PeirceOne he` is primitive in `PeirceOne he`, then
`c.val` is primitive in `J`. -/
private lemma isPrimitiveIdempotent_val_of_peirceOne {e : J} {he : IsIdempotentElem e}
    {c : PeirceOne he} (hc : IsPrimitiveIdempotent c) :
    IsPrimitiveIdempotent c.val := by
  refine ⟨?_, fun h0 ↦ hc.2.1 (PeirceOne.ext h0), fun u v hu hv huv hadd ↦ ?_⟩
  · rw [IsIdempotentElem, ← PeirceOne.mul_val, hc.1.eq]
  · have hmem_of_split : ∀ w z : J, IsIdempotentElem w → IsIdempotentElem z →
        w + z = c.val → w ∈ peirceOne ℝ e := fun w z hw hz hsum' ↦ by
      have hnonneg : ∀ q : J, IsIdempotentElem q → 0 ≤ ⟪1 - e, q⟫_ℝ := fun q hq ↦ by
        rw [inner_one_sub_idem_eq he hq]
        have h2 : 0 ≤ ⟪peirceProjHalf ℝ e q, peirceProjHalf ℝ e q⟫_ℝ := real_inner_self_nonneg
        have h0 : 0 ≤ ⟪peirceProjZero ℝ e q, peirceProjZero ℝ e q⟫_ℝ := real_inner_self_nonneg
        linarith
      have hsum0 : ⟪1 - e, w⟫_ℝ + ⟪1 - e, z⟫_ℝ = 0 := by
        rw [← inner_add_right, hsum']
        have h0 : (1 - e) * c.val = 0 := by
          rw [sub_mul, one_mul, (mem_peirceOne_iff ℝ).mp c.mem, sub_self]
        calc ⟪1 - e, c.val⟫_ℝ = ⟪(1 - e) * c.val, 1⟫_ℝ := by
              rw [EuclideanJordanAlgebra.inner_mul_left, mul_one]
          _ = 0 := by rw [h0, inner_zero_left]
      have hw0 : ⟪1 - e, w⟫_ℝ = 0 := by linarith [hnonneg w hw, hnonneg z hz]
      rw [inner_one_sub_idem_eq he hw] at hw0
      have h2_nonneg : 0 ≤ ⟪peirceProjHalf ℝ e w, peirceProjHalf ℝ e w⟫_ℝ := real_inner_self_nonneg
      have h0_nonneg : 0 ≤ ⟪peirceProjZero ℝ e w, peirceProjZero ℝ e w⟫_ℝ := real_inner_self_nonneg
      have h20 : ⟪peirceProjHalf ℝ e w, peirceProjHalf ℝ e w⟫_ℝ = 0 := by linarith
      have h00 : ⟪peirceProjZero ℝ e w, peirceProjZero ℝ e w⟫_ℝ = 0 := by linarith
      have hw2 : peirceProjHalf ℝ e w = 0 := inner_self_eq_zero.mp h20
      have hw0' : peirceProjZero ℝ e w = 0 := inner_self_eq_zero.mp h00
      have hwd := eq_peirceProjOne_add_peirceProjHalf_add_peirceProjZero ℝ e w
      rw [hw2, hw0', add_zero, add_zero] at hwd
      rw [hwd]
      exact peirceProjOne_mem_peirceOne ℝ he w
    have hu_mem : u ∈ peirceOne ℝ e := hmem_of_split u v hu hv hadd
    have hv_mem : v ∈ peirceOne ℝ e := hmem_of_split v u hv hu (add_comm u v ▸ hadd)
    let u' : PeirceOne he := ⟨u, hu_mem⟩
    let v' : PeirceOne he := ⟨v, hv_mem⟩
    have hu' : IsIdempotentElem u' := PeirceOne.ext hu.eq
    have hv' : IsIdempotentElem v' := PeirceOne.ext hv.eq
    have huv' : u' * v' = 0 := PeirceOne.ext huv
    have hadd' : u' + v' = c := PeirceOne.ext hadd
    rcases hc.2.2 u' v' hu' hv' huv' hadd' with h0 | h0
    · left; exact congrArg PeirceOne.val h0
    · right; exact congrArg PeirceOne.val h0

/-- **Simultaneous diagonalization (Faraut–Korányi, Lemma X.2.2)**: two elements `x, y : J` of a
finite-dimensional Euclidean Jordan algebra operator-commute if and only if they share a common
Jordan frame `F : JordanFrame J (jordanRank J)` in which both are diagonal. -/
theorem operatorCommute_iff_exists_common_jordanFrame [FiniteDimensional ℝ J] {x y : J} :
    OperatorCommute x y ↔
      ∃ (F : JordanFrame J (jordanRank J)) (a b : Fin (jordanRank J) → ℝ),
        x = ∑ i, a i • F.idem i ∧ y = ∑ i, b i • F.idem i := by
  constructor
  · intro hcomm
    obtain ⟨k, α, e, hinj, hidem, _, horth, hsum, hx_eq, _⟩ := exists_spectral_decomp_distinct x
    have hy_decomp : y = ∑ i, peirceProjOne ℝ (e i) y :=
      eq_sum_peirceProjOne_of_operatorCommute hinj hidem horth hsum (hx_eq.symm ▸ hcomm)
    have hsub : ∀ i : Fin k, ∃ (r : ℕ) (F : JordanFrame (PeirceOne (hidem i)) r) (b : Fin r → ℝ),
        (⟨peirceProjOne ℝ (e i) y, peirceProjOne_mem_peirceOne ℝ (hidem i) y⟩ :
          PeirceOne (hidem i)) = ∑ j, b j • F.idem j := fun i ↦ by
      obtain ⟨r, F, b, hb⟩ := exists_jordanFrame_spectral_decomp
        (⟨peirceProjOne ℝ (e i) y, peirceProjOne_mem_peirceOne ℝ (hidem i) y⟩ :
          PeirceOne (hidem i))
      exact ⟨r, F, b, hb.symm⟩
    choose r Fsub bsub hbsub using hsub
    let σ := Σ i : Fin k, Fin (r i)
    let N : ℕ := Fintype.card σ
    let eqv : Fin N ≃ σ := (Fintype.equivFin σ).symm
    let idem : Fin N → J := fun idx ↦ ((Fsub (eqv idx).1).idem (eqv idx).2).val
    let a' : Fin N → ℝ := fun idx ↦ α (eqv idx).1
    let b' : Fin N → ℝ := fun idx ↦ bsub (eqv idx).1 (eqv idx).2
    have hsum_val : ∀ (i : Fin k) (f : Fin (r i) → PeirceOne (hidem i)),
        (∑ j : Fin (r i), f j).val = ∑ j : Fin (r i), (f j).val := fun i f ↦ by
      have h : ∀ s : Finset (Fin (r i)), (∑ j ∈ s, f j).val = ∑ j ∈ s, (f j).val := by
        intro s
        induction s using Finset.cons_induction with
        | empty => rfl
        | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PeirceOne.add_val, ih]
      exact h Finset.univ
    let F : JordanFrame J N :=
      { idem := idem
        isPrimitive := fun idx ↦
          isPrimitiveIdempotent_val_of_peirceOne ((Fsub (eqv idx).1).isPrimitive (eqv idx).2)
        orthogonal := fun idx₁ idx₂ hne ↦ by
          by_cases h1 : (eqv idx₁).1 = (eqv idx₂).1
          · cases hidx₁ : eqv idx₁ with
            | mk i₁ j₁ =>
              cases hidx₂ : eqv idx₂ with
              | mk i₂ j₂ =>
                simp only [hidx₁, hidx₂] at h1
                subst h1
                have hjne : j₁ ≠ j₂ := fun h ↦
                  hne (eqv.injective (by rw [hidx₁, hidx₂, h]))
                have h0 := congrArg PeirceOne.val ((Fsub i₁).orthogonal hjne)
                change ((Fsub (eqv idx₁).1).idem (eqv idx₁).2).val *
                  ((Fsub (eqv idx₂).1).idem (eqv idx₂).2).val = 0
                rw [hidx₁, hidx₂]
                exact h0
          · have hm₁ : ((Fsub (eqv idx₁).1).idem (eqv idx₁).2).val ∈
                peirceOne ℝ (e (eqv idx₁).1) := ((Fsub (eqv idx₁).1).idem (eqv idx₁).2).mem
            have hm₂ : ((Fsub (eqv idx₂).1).idem (eqv idx₂).2).val ∈
                peirceZero ℝ (e (eqv idx₁).1) := by
              have hm₂' : ((Fsub (eqv idx₂).1).idem (eqv idx₂).2).val ∈
                  peirceOne ℝ (e (eqv idx₂).1) := ((Fsub (eqv idx₂).1).idem (eqv idx₂).2).mem
              have he1_0 : e (eqv idx₁).1 ∈ peirceZero ℝ (e (eqv idx₂).1) :=
                (mem_peirceZero_iff ℝ).mpr (horth (Ne.symm h1))
              rw [mem_peirceZero_iff, mul_comm]
              exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ (hidem (eqv idx₂).1)
                hm₂' he1_0
            exact mul_eq_zero_of_mem_peirceOne_of_mem_peirceZero ℝ (hidem (eqv idx₁).1) hm₁ hm₂
        sum_eq_one := by
          calc ∑ idx : Fin N, idem idx
              = ∑ p : σ, ((Fsub p.1).idem p.2).val :=
                  Equiv.sum_comp eqv (fun p : σ ↦ ((Fsub p.1).idem p.2).val)
            _ = ∑ i : Fin k, ∑ j : Fin (r i), ((Fsub i).idem j).val :=
                  Fintype.sum_sigma (fun p : σ ↦ ((Fsub p.1).idem p.2).val)
            _ = ∑ i : Fin k, (∑ j : Fin (r i), (Fsub i).idem j).val :=
                  Finset.sum_congr rfl fun i _ ↦ (hsum_val i _).symm
            _ = ∑ i : Fin k, e i := Finset.sum_congr rfl fun i _ ↦ by rw [(Fsub i).sum_eq_one]; rfl
            _ = 1 := hsum }
    have hx_F : x = ∑ idx : Fin N, a' idx • F.idem idx := by
      calc x = ∑ i : Fin k, α i • e i := hx_eq.symm
        _ = ∑ i : Fin k, α i • (∑ j : Fin (r i), (Fsub i).idem j).val :=
            Finset.sum_congr rfl fun i _ ↦ by rw [(Fsub i).sum_eq_one]; rfl
        _ = ∑ i : Fin k, ∑ j : Fin (r i), α i • ((Fsub i).idem j).val :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hsum_val, Finset.smul_sum]
        _ = ∑ p : σ, α p.1 • ((Fsub p.1).idem p.2).val :=
            (Fintype.sum_sigma (fun p : σ ↦ α p.1 • ((Fsub p.1).idem p.2).val)).symm
        _ = ∑ idx : Fin N, a' idx • F.idem idx :=
            (Equiv.sum_comp eqv (fun p : σ ↦ α p.1 • ((Fsub p.1).idem p.2).val)).symm
    have hy_F : y = ∑ idx : Fin N, b' idx • F.idem idx := by
      calc y = ∑ i : Fin k, peirceProjOne ℝ (e i) y := hy_decomp
        _ = ∑ i : Fin k, (∑ j : Fin (r i), bsub i j • (Fsub i).idem j).val :=
            Finset.sum_congr rfl fun i _ ↦ congrArg PeirceOne.val (hbsub i)
        _ = ∑ i : Fin k, ∑ j : Fin (r i), bsub i j • ((Fsub i).idem j).val :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [hsum_val]; exact Finset.sum_congr rfl fun j _ ↦ rfl
        _ = ∑ p : σ, bsub p.1 p.2 • ((Fsub p.1).idem p.2).val :=
            (Fintype.sum_sigma (fun p : σ ↦ bsub p.1 p.2 • ((Fsub p.1).idem p.2).val)).symm
        _ = ∑ idx : Fin N, b' idx • F.idem idx :=
            (Equiv.sum_comp eqv (fun p : σ ↦ bsub p.1 p.2 • ((Fsub p.1).idem p.2).val)).symm
    have hN : N = jordanRank J := jordanFrame_card_eq_rank F
    let eFin : Fin (jordanRank J) ≃ Fin N := finCongr hN.symm
    let F' : JordanFrame J (jordanRank J) :=
      { idem := fun idx ↦ F.idem (eFin idx)
        isPrimitive := fun idx ↦ F.isPrimitive (eFin idx)
        orthogonal := fun i j hij ↦ F.orthogonal (eFin.injective.ne hij)
        sum_eq_one := (Equiv.sum_comp eFin F.idem).trans F.sum_eq_one }
    refine ⟨F', fun idx ↦ a' (eFin idx), fun idx ↦ b' (eFin idx), ?_, ?_⟩
    · exact hx_F.trans (Equiv.sum_comp eFin fun idx ↦ a' idx • F.idem idx).symm
    · exact hy_F.trans (Equiv.sum_comp eFin fun idx ↦ b' idx • F.idem idx).symm
  · rintro ⟨F, a, b, rfl, rfl⟩
    exact operatorCommute_of_common_jordanFrame F a b

end SimultaneousDiagonalization

/-! ### 2. Diagonal maps `diag` and `Diag` -/

section DiagMaps

variable {J : Type*} [EuclideanJordanAlgebra J]

/-- Diagonal coordinate extraction of `z : J` with respect to a Jordan frame `F : JordanFrame J r`,
sending `z` to the Euclidean vector `(⟪z, F.idem i⟫_ℝ)_i ∈ EuclideanSpace ℝ (Fin r)`. -/
def diag {r : ℕ} (z : J) (F : JordanFrame J r) : EuclideanSpace ℝ (Fin r) :=
  WithLp.toLp 2 fun i ↦ ⟪z, F.idem i⟫_ℝ

/-- Coordinate evaluation of `diag`. -/
@[simp]
theorem diag_apply {r : ℕ} (z : J) (F : JordanFrame J r) (i : Fin r) :
    (diag z F).ofLp i = ⟪z, F.idem i⟫_ℝ := rfl

/-- `diag · F` is additive in the first argument. -/
theorem diag_add {r : ℕ} (x y : J) (F : JordanFrame J r) :
    diag (x + y) F = diag x F + diag y F := by
  ext i
  change ⟪x + y, F.idem i⟫_ℝ = ⟪x, F.idem i⟫_ℝ + ⟪y, F.idem i⟫_ℝ
  exact inner_add_left x y (F.idem i)

/-- `diag · F` is homogeneous in the first argument. -/
theorem diag_smul {r : ℕ} (a : ℝ) (x : J) (F : JordanFrame J r) :
    diag (a • x) F = a • diag x F := by
  ext i
  change ⟪a • x, F.idem i⟫_ℝ = a * ⟪x, F.idem i⟫_ℝ
  exact real_inner_smul_left x (F.idem i) a

/-- `diag 0 F = 0`. -/
@[simp]
theorem diag_zero {r : ℕ} (F : JordanFrame J r) : diag (0 : J) F = 0 := by
  ext i
  change ⟪(0 : J), F.idem i⟫_ℝ = 0
  exact inner_zero_left (F.idem i)

/-- Diagonal reconstruction of an element of `J` from a Euclidean vector `u` and a Jordan frame
`F : JordanFrame J r`: `Diag u F := ∑ i, u.ofLp i • F.idem i`. -/
def Diag {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (F : JordanFrame J r) : J :=
  ∑ i, u.ofLp i • F.idem i

/-- Definitional unfolding of `Diag`. -/
theorem Diag_def {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (F : JordanFrame J r) :
    Diag u F = ∑ i, u.ofLp i • F.idem i := rfl

/-- `Diag · F` is additive. -/
theorem Diag_add {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) (F : JordanFrame J r) :
    Diag (u + v) F = Diag u F + Diag v F := by
  simp only [Diag_def, PiLp.add_apply, add_smul, Finset.sum_add_distrib]

/-- `Diag · F` is homogeneous. -/
theorem Diag_smul {r : ℕ} (a : ℝ) (u : EuclideanSpace ℝ (Fin r)) (F : JordanFrame J r) :
    Diag (a • u) F = a • Diag u F := by
  simp only [Diag_def, PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

/-- `Diag 0 F = 0`. -/
@[simp]
theorem Diag_zero {r : ℕ} (F : JordanFrame J r) : Diag (0 : EuclideanSpace ℝ (Fin r)) F = 0 := by
  simp [Diag_def]

/-- Product of two diagonal elements in the same Jordan frame `F`. -/
theorem Diag_mul_Diag {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) (F : JordanFrame J r) :
    Diag u F * Diag v F = Diag (WithLp.toLp 2 fun i ↦ u.ofLp i * v.ofLp i) F := by
  simp only [Diag_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_eq_single i]
  · rw [smul_mul_smul_comm, (F.idem_isIdempotent i).eq]
  · intro j _ hji
    rw [smul_mul_smul_comm, F.orthogonal hji.symm, smul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Inner product of any `z : J` with `Diag u F` equals `⟪diag z F, u⟫_ℝ`. -/
theorem inner_Diag_eq_inner_diag {r : ℕ} (z : J) (u : EuclideanSpace ℝ (Fin r))
    (F : JordanFrame J r) :
    ⟪z, Diag u F⟫_ℝ = ⟪diag z F, u⟫_ℝ := by
  rw [Diag_def, inner_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, RCLike.inner_apply, conj_trivial, diag_apply, mul_comm]

/-- `diag (z * Diag u F) F` is the coordinatewise product `((diag z F) i * u i)_i`. -/
theorem diag_mul_Diag {r : ℕ} (z : J) (u : EuclideanSpace ℝ (Fin r)) (F : JordanFrame J r) :
    diag (z * Diag u F) F = WithLp.toLp 2 fun i ↦ (diag z F).ofLp i * u.ofLp i := by
  ext i
  change ⟪z * Diag u F, F.idem i⟫_ℝ = (diag z F).ofLp i * u.ofLp i
  rw [EuclideanJordanAlgebra.inner_mul_left, Diag_def, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, (F.idem_isIdempotent i).eq, real_inner_smul_right, diag_apply, mul_comm]
  · intro j _ hji
    rw [smul_mul_assoc, F.orthogonal hji, smul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

section CanonicalInnerDiag

variable [FiniteDimensional ℝ J] [IsCanonicalTraceInner J]

/-- Under `IsCanonicalTraceInner J`, `diag` is left inverse to `Diag`: `diag (Diag u F) F = u`. -/
@[simp]
theorem diag_Diag {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (F : JordanFrame J r) :
    diag (Diag u F) F = u := by
  ext i
  rw [diag_apply, Diag_def, sum_inner, Finset.sum_eq_single i]
  · rw [real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_eq_one_of_isPrimitiveIdempotent (F.isPrimitive i), one_pow, mul_one]
  · intro j _ hji
    rw [real_inner_smul_left, F.inner_idem_eq_zero_of_ne hji, mul_zero]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Under `IsCanonicalTraceInner J`, `Diag · F` is an inner-product isometry:
`⟪Diag u F, Diag v F⟫_ℝ = ⟪u, v⟫_ℝ`. -/
theorem inner_Diag_eq {r : ℕ} (u v : EuclideanSpace ℝ (Fin r)) (F : JordanFrame J r) :
    ⟪Diag u F, Diag v F⟫_ℝ = ⟪u, v⟫_ℝ := by
  rw [inner_Diag_eq_inner_diag, diag_Diag]

/-- Under `IsCanonicalTraceInner J`, `Diag · F` preserves norms: `‖Diag u F‖ = ‖u‖`. -/
theorem norm_Diag {r : ℕ} (u : EuclideanSpace ℝ (Fin r)) (F : JordanFrame J r) :
    ‖Diag u F‖ = ‖u‖ := by
  have hsq : ‖Diag u F‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_Diag_eq]
  nlinarith [norm_nonneg (Diag u F), norm_nonneg u]

/-- Under `IsCanonicalTraceInner J`, Pythagorean identity for the projection onto `Diag · F`. -/
private lemma norm_sub_Diag_diag_sq {r : ℕ} (z : J) (F : JordanFrame J r) :
    ‖z - Diag (diag z F) F‖ ^ 2 = ‖z‖ ^ 2 - ‖diag z F‖ ^ 2 := by
  have h1 : ⟪Diag (diag z F) F, z⟫_ℝ = ⟪diag z F, diag z F⟫_ℝ := by
    rw [real_inner_comm, inner_Diag_eq_inner_diag]
  have h2 : ⟪z, Diag (diag z F) F⟫_ℝ = ⟪diag z F, diag z F⟫_ℝ := inner_Diag_eq_inner_diag _ _ _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    h1, h2, inner_Diag_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- Under `IsCanonicalTraceInner J`, `diag · F` is contractive: `‖diag z F‖ ≤ ‖z‖`. -/
theorem norm_diag_le {r : ℕ} (z : J) (F : JordanFrame J r) :
    ‖diag z F‖ ≤ ‖z‖ := by
  have hnonneg : 0 ≤ ‖z - Diag (diag z F) F‖ ^ 2 := sq_nonneg _
  rw [norm_sub_Diag_diag_sq] at hnonneg
  nlinarith [norm_nonneg (diag z F), norm_nonneg z]

/-- Under `IsCanonicalTraceInner J`, `‖diag z F‖ = ‖z‖` iff `z = Diag (diag z F) F`. -/
theorem norm_diag_eq_iff {r : ℕ} (z : J) (F : JordanFrame J r) :
    ‖diag z F‖ = ‖z‖ ↔ z = Diag (diag z F) F := by
  constructor
  · intro h
    have hexpand := norm_sub_Diag_diag_sq z F
    rw [h, sub_self] at hexpand
    have h0 : ‖z - Diag (diag z F) F‖ = 0 := by nlinarith [norm_nonneg (z - Diag (diag z F) F)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  · intro hz
    conv_rhs => rw [hz]
    rw [norm_Diag]

end CanonicalInnerDiag

end DiagMaps

/-! ### 3. Ordered Jordan frame sets `frames` and `commonFrames` -/

section OrderedFrames

variable {J : Type*} [EuclideanJordanAlgebra J] [FiniteDimensional ℝ J]

/-- The set of Jordan frames `F` of length `jordanRank J` that diagonalize `x : J` with
eigenvalues ordered non-increasingly (`Antitone (diag x F).ofLp`). -/
def frames (x : J) : Set (JordanFrame J (jordanRank J)) :=
  {F | x = Diag (diag x F) F ∧ Antitone (diag x F).ofLp}

/-- Membership characterization of `frames`. -/
theorem mem_frames_iff {x : J} {F : JordanFrame J (jordanRank J)} :
    F ∈ frames x ↔ x = Diag (diag x F) F ∧ Antitone (diag x F).ofLp := Iff.rfl

/-- The set of Jordan frames in `frames x` that simultaneously diagonalize `y : J`. -/
def commonFrames (x y : J) : Set (JordanFrame J (jordanRank J)) :=
  {F | F ∈ frames x ∧ y = Diag (diag y F) F}

/-- Membership characterization of `commonFrames`. -/
theorem mem_commonFrames_iff {x y : J} {F : JordanFrame J (jordanRank J)} :
    F ∈ commonFrames x y ↔ F ∈ frames x ∧ y = Diag (diag y F) F := Iff.rfl

/-- `commonFrames x y` is a subset of `frames x`. -/
theorem commonFrames_subset_frames (x y : J) : commonFrames x y ⊆ frames x :=
  fun _ h ↦ h.1

/-- Every frame in `frames x` is a common frame for `(x, x)`. -/
theorem commonFrames_self (x : J) : commonFrames x x = frames x := by
  ext F
  simp only [mem_commonFrames_iff, mem_frames_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1⟩⟩

/-- If `F ∈ commonFrames x y₁` and `F ∈ commonFrames x y₂`, then `F` also belongs to
`commonFrames x (a • y₁ + b • y₂)` for all `a b : ℝ`. -/
theorem mem_commonFrames_add_smul {x y₁ y₂ : J} {F : JordanFrame J (jordanRank J)}
    (h₁ : F ∈ commonFrames x y₁) (h₂ : F ∈ commonFrames x y₂) (a b : ℝ) :
    F ∈ commonFrames x (a • y₁ + b • y₂) := by
  refine ⟨h₁.1, ?_⟩
  rw [diag_add, diag_smul, diag_smul, Diag_add, Diag_smul, Diag_smul, ← h₁.2, ← h₂.2]

section CanonicalInnerFrames

variable [IsCanonicalTraceInner J]

/-- For every `x : J`, the set `frames x` of non-increasing spectral Jordan frames is nonempty. -/
theorem frames_nonempty (x : J) : (frames x).Nonempty := by
  obtain ⟨F, α, hx⟩ := exists_jordanFrame_spectral_decomp_rank x
  let σ : Equiv.Perm (Fin (jordanRank J)) := Tuple.sortDesc α
  let F' : JordanFrame J (jordanRank J) := F.reindex σ
  let u : EuclideanSpace ℝ (Fin (jordanRank J)) := WithLp.toLp 2 (α ∘ σ)
  have hx' : x = Diag u F' := by
    rw [hx, Diag_def]
    exact (Equiv.sum_comp σ fun i ↦ α i • F.idem i).symm
  have hdiag : diag x F' = u := by rw [hx', diag_Diag]
  refine ⟨F', ?_, ?_⟩
  · rw [hdiag]; exact hx'
  · rw [hdiag]; exact Tuple.antitone_sortDesc α

/-- `(commonFrames x y).Nonempty` holds if and only if `OperatorCommute x y`. -/
theorem commonFrames_nonempty_iff {x y : J} :
    (commonFrames x y).Nonempty ↔ OperatorCommute x y := by
  constructor
  · rintro ⟨F, ⟨hx, _⟩, hy⟩
    rw [operatorCommute_iff_exists_common_jordanFrame]
    exact ⟨F, (diag x F).ofLp, (diag y F).ofLp, hx, hy⟩
  · intro hcomm
    obtain ⟨F, a, b, hx, hy⟩ := operatorCommute_iff_exists_common_jordanFrame.mp hcomm
    let σ : Equiv.Perm (Fin (jordanRank J)) := Tuple.sortDesc a
    let F' : JordanFrame J (jordanRank J) := F.reindex σ
    let u : EuclideanSpace ℝ (Fin (jordanRank J)) := WithLp.toLp 2 (a ∘ σ)
    let v : EuclideanSpace ℝ (Fin (jordanRank J)) := WithLp.toLp 2 (b ∘ σ)
    have hx' : x = Diag u F' := by
      rw [hx, Diag_def]
      exact (Equiv.sum_comp σ fun i ↦ a i • F.idem i).symm
    have hy' : y = Diag v F' := by
      rw [hy, Diag_def]
      exact (Equiv.sum_comp σ fun i ↦ b i • F.idem i).symm
    have hdx : diag x F' = u := by rw [hx', diag_Diag]
    have hdy : diag y F' = v := by rw [hy', diag_Diag]
    refine ⟨F', ⟨?_, ?_⟩, ?_⟩
    · rw [hdx]; exact hx'
    · rw [hdx]; exact Tuple.antitone_sortDesc a
    · rw [hdy]; exact hy'

/-- Under `IsCanonicalTraceInner J`, any common frame for `(x, y)` is also a common frame for
`(x, a • y + b • 1)`. -/
theorem mem_commonFrames_smul_add_smul_one {x y : J} {F : JordanFrame J (jordanRank J)}
    (h : F ∈ commonFrames x y) (a b : ℝ) :
    F ∈ commonFrames x (a • y + b • 1) := by
  have h1 : F ∈ commonFrames x (1 : J) := by
    refine ⟨h.1, ?_⟩
    have hu : (1 : J) = Diag (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) F := by
      simp [Diag_def, F.sum_eq_one]
    have hd : diag (1 : J) F = WithLp.toLp 2 fun _ ↦ (1 : ℝ) := by
      rw [hu, diag_Diag]
    rw [hd]; exact hu
  exact mem_commonFrames_add_smul h h1 a b

end CanonicalInnerFrames

end OrderedFrames

/-! ### 4. Concrete `[Nontrivial]` models: `ℝ` and `DiagJordan r` -/

section ConcreteModels

/-- The field `ℝ` is a canonical rank-1 Euclidean Jordan algebra with its standard multiplication
and inner product. -/
noncomputable instance instEuclideanJordanAlgebraReal : EuclideanJordanAlgebra ℝ where
  smul_zero := smul_zero
  smul_add := smul_add
  add_smul := add_smul
  zero_smul := _root_.zero_smul ℝ
  norm_smul_le := norm_smul_le
  norm_sq_eq_re_inner := InnerProductSpace.norm_sq_eq_re_inner
  conj_inner_symm := InnerProductSpace.conj_inner_symm
  add_left := InnerProductSpace.add_left
  smul_left := InnerProductSpace.smul_left
  inner_mul_left x y z := by
    simp only [RCLike.inner_apply, conj_trivial]
    ring

/-- Every nonzero idempotent in `ℝ` equals `1`, and `1 : ℝ` is a primitive idempotent. -/
theorem isPrimitiveIdempotent_one_real : IsPrimitiveIdempotent (1 : ℝ) := by
  refine ⟨IsIdempotentElem.one, one_ne_zero, fun a b _ _ hab _ ↦ ?_⟩
  exact mul_eq_zero.mp hab

/-- The canonical rank-1 Jordan frame on `ℝ` consisting of the single idempotent `1`. -/
def jordanFrameReal : JordanFrame ℝ 1 where
  idem _ := 1
  isPrimitive _ := isPrimitiveIdempotent_one_real
  orthogonal i j hij := absurd (Subsingleton.elim i j) hij
  sum_eq_one := by simp

/-- The Jordan rank of `ℝ` is `1`. -/
@[simp]
theorem jordanRank_real : jordanRank ℝ = 1 :=
  (jordanFrame_card_eq_rank jordanFrameReal).symm

/-- `ℝ` has the canonical trace inner product (`⟪x, y⟫_ℝ = x * y = jordanTrace ℝ (x * y)`). -/
instance instIsCanonicalTraceInnerReal : IsCanonicalTraceInner ℝ := by
  rw [isCanonicalTraceInner_iff_norm_primitive]
  intro c hc
  have hc1 : c = 1 := by
    have hsq : c * (c - 1) = 0 := by
      have h := hc.1.eq
      linarith
    rcases mul_eq_zero.mp hsq with h0 | h1
    · exact absurd h0 hc.2.1
    · linarith
  rw [hc1, norm_one]

/-- The commutative associative Euclidean Jordan algebra `DiagJordan r` of diagonal `r`-tuples
over `ℝ` with coordinatewise multiplication and standard `L²` inner product. -/
@[ext]
structure DiagJordan (r : ℕ) where
  /-- Underlying vector in `EuclideanSpace ℝ (Fin r)`. -/
  toLp : EuclideanSpace ℝ (Fin r)

namespace DiagJordan

variable {r : ℕ}

/-- Coordinate evaluation of an element of `DiagJordan r`. -/
def coord (x : DiagJordan r) (i : Fin r) : ℝ := x.toLp.ofLp i

/-- Zero element of `DiagJordan r`. -/
instance : Zero (DiagJordan r) := ⟨⟨0⟩⟩

/-- Multiplicative identity `(1, ..., 1)` of `DiagJordan r`. -/
instance : One (DiagJordan r) := ⟨⟨WithLp.toLp 2 fun _ ↦ (1 : ℝ)⟩⟩

/-- Coordinatewise addition on `DiagJordan r`. -/
instance : Add (DiagJordan r) := ⟨fun x y ↦ ⟨x.toLp + y.toLp⟩⟩

/-- Coordinatewise negation on `DiagJordan r`. -/
instance : Neg (DiagJordan r) := ⟨fun x ↦ ⟨-x.toLp⟩⟩

/-- Coordinatewise subtraction on `DiagJordan r`. -/
instance : Sub (DiagJordan r) := ⟨fun x y ↦ ⟨x.toLp - y.toLp⟩⟩

/-- Coordinatewise Jordan multiplication on `DiagJordan r`. -/
instance : Mul (DiagJordan r) :=
  ⟨fun x y ↦ ⟨WithLp.toLp 2 fun i ↦ x.toLp.ofLp i * y.toLp.ofLp i⟩⟩

/-- Natural scalar multiplication on `DiagJordan r`. -/
instance : SMul ℕ (DiagJordan r) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

/-- Integer scalar multiplication on `DiagJordan r`. -/
instance : SMul ℤ (DiagJordan r) := ⟨fun n x ↦ ⟨n • x.toLp⟩⟩

/-- Real scalar multiplication on `DiagJordan r`. -/
instance : SMul ℝ (DiagJordan r) := ⟨fun a x ↦ ⟨a • x.toLp⟩⟩

/-- Natural cast into `DiagJordan r`. -/
instance : NatCast (DiagJordan r) := ⟨fun n ↦ ⟨WithLp.toLp 2 fun _ ↦ (n : ℝ)⟩⟩

/-- Integer cast into `DiagJordan r`. -/
instance : IntCast (DiagJordan r) := ⟨fun n ↦ ⟨WithLp.toLp 2 fun _ ↦ (n : ℝ)⟩⟩

@[simp] theorem zero_toLp : (0 : DiagJordan r).toLp = 0 := rfl

@[simp] theorem one_toLp_apply (i : Fin r) : ((1 : DiagJordan r).toLp).ofLp i = 1 := rfl

@[simp] theorem add_toLp (x y : DiagJordan r) : (x + y).toLp = x.toLp + y.toLp := rfl

@[simp] theorem neg_toLp (x : DiagJordan r) : (-x).toLp = -x.toLp := rfl

@[simp] theorem sub_toLp (x y : DiagJordan r) : (x - y).toLp = x.toLp - y.toLp := rfl

@[simp] theorem mul_toLp_apply (x y : DiagJordan r) (i : Fin r) :
    (x * y).toLp.ofLp i = x.toLp.ofLp i * y.toLp.ofLp i := rfl

@[simp] theorem smul_toLp (a : ℝ) (x : DiagJordan r) : (a • x).toLp = a • x.toLp := rfl

/-- Standard `L²` distance on `DiagJordan r`. -/
noncomputable instance : Dist (DiagJordan r) := ⟨fun x y ↦ dist x.toLp y.toLp⟩

/-- Standard `L²` norm on `DiagJordan r`. -/
noncomputable instance : Norm (DiagJordan r) := ⟨fun x ↦ ‖x.toLp‖⟩

/-- Standard `L²` inner product on `DiagJordan r`. -/
noncomputable instance : Inner ℝ (DiagJordan r) := ⟨fun x y ↦ ⟪x.toLp, y.toLp⟫_ℝ⟩

/-- `DiagJordan r` is a Euclidean Jordan algebra. -/
noncomputable instance instEuclideanJordanAlgebra : EuclideanJordanAlgebra (DiagJordan r) where
  add_assoc x y z := DiagJordan.ext (add_assoc x.toLp y.toLp z.toLp)
  zero_add x := DiagJordan.ext (zero_add x.toLp)
  add_zero x := DiagJordan.ext (add_zero x.toLp)
  nsmul := (· • ·)
  nsmul_zero x := DiagJordan.ext (zero_nsmul x.toLp)
  nsmul_succ n x := DiagJordan.ext (succ_nsmul x.toLp n)
  zsmul := (· • ·)
  zsmul_zero' x := DiagJordan.ext (zero_zsmul x.toLp)
  zsmul_succ' n x := DiagJordan.ext (SubNegMonoid.zsmul_succ' n x.toLp)
  zsmul_neg' n x := DiagJordan.ext (SubNegMonoid.zsmul_neg' n x.toLp)
  neg_add_cancel x := DiagJordan.ext (neg_add_cancel x.toLp)
  sub_eq_add_neg x y := DiagJordan.ext (sub_eq_add_neg x.toLp y.toLp)
  add_comm x y := DiagJordan.ext (add_comm x.toLp y.toLp)
  left_distrib x y z := DiagJordan.ext (by ext i; simp [mul_add])
  right_distrib x y z := DiagJordan.ext (by ext i; simp [add_mul])
  zero_mul x := DiagJordan.ext (by ext i; simp)
  mul_zero x := DiagJordan.ext (by ext i; simp)
  one_mul x := DiagJordan.ext (by ext i; simp)
  mul_one x := DiagJordan.ext (by ext i; simp)
  mul_comm x y := DiagJordan.ext (by ext i; simp [mul_comm])
  natCast_zero := DiagJordan.ext (by ext i; change ((0 : ℕ) : ℝ) = 0; simp)
  natCast_succ n := DiagJordan.ext (by ext i; change ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1; simp)
  intCast_ofNat n := DiagJordan.ext (by ext i; change ((n : ℤ) : ℝ) = (n : ℝ); simp)
  intCast_negSucc n := DiagJordan.ext (by
    ext i
    change ((Int.negSucc n : ℤ) : ℝ) = -(((n + 1 : ℕ) : ℝ))
    simp)
  dist_self x := dist_self x.toLp
  dist_comm x y := dist_comm x.toLp y.toLp
  dist_triangle x y z := dist_triangle x.toLp y.toLp z.toLp
  eq_of_dist_eq_zero h := DiagJordan.ext (eq_of_dist_eq_zero h)
  dist_eq x y := NormedAddCommGroup.dist_eq x.toLp y.toLp
  one_smul x := DiagJordan.ext (_root_.one_smul ℝ x.toLp)
  mul_smul a b x := DiagJordan.ext (mul_smul a b x.toLp)
  smul_zero a := DiagJordan.ext (_root_.smul_zero a)
  smul_add a x y := DiagJordan.ext (_root_.smul_add a x.toLp y.toLp)
  add_smul a b x := DiagJordan.ext (_root_.add_smul a b x.toLp)
  zero_smul x := DiagJordan.ext (_root_.zero_smul ℝ x.toLp)
  norm_smul_le a x := norm_smul_le a x.toLp
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.toLp
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.toLp y.toLp
  add_left x y z := InnerProductSpace.add_left x.toLp y.toLp z.toLp
  smul_left x y a := InnerProductSpace.smul_left x.toLp y.toLp a
  smul_comm a x y := DiagJordan.ext (by ext i; simp [mul_left_comm])
  smul_assoc a x y := DiagJordan.ext (by ext i; simp [mul_assoc])
  lmul_comm_rmul_rmul x y := DiagJordan.ext (by ext i; simp; ring)
  inner_mul_left x y z := by
    change ⟪(x * y).toLp, z.toLp⟫_ℝ = ⟪x.toLp, (y * z).toLp⟫_ℝ
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_toLp_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Linear isometry equivalence between `DiagJordan r` and `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def toLpLinearIsometryEquiv (r : ℕ) :
    DiagJordan r ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r) where
  toFun := DiagJordan.toLp
  invFun := DiagJordan.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

/-- `DiagJordan r` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ (DiagJordan r) :=
  (toLpLinearIsometryEquiv r).symm.toLinearEquiv.finiteDimensional

/-- `DiagJordan (r + 1)` is nontrivial. -/
instance instNontrivialSucc : Nontrivial (DiagJordan (r + 1)) :=
  ⟨⟨1, 0, fun h ↦ by
    have h0 := congrArg (fun x : DiagJordan (r + 1) ↦ x.toLp.ofLp 0) h
    norm_num at h0⟩⟩

/-- The `i`-th standard basis idempotent in `DiagJordan r`. -/
def basisIdem (i : Fin r) : DiagJordan r :=
  ⟨WithLp.toLp 2 fun j ↦ if j = i then (1 : ℝ) else 0⟩

/-- Coordinate formula for `basisIdem i`. -/
@[simp]
theorem basisIdem_apply (i j : Fin r) :
    (basisIdem i).toLp.ofLp j = if j = i then 1 else 0 := rfl

/-- Every standard basis idempotent `basisIdem i` in `DiagJordan r` is a primitive idempotent. -/
theorem isPrimitiveIdempotent_basisIdem (i : Fin r) :
    IsPrimitiveIdempotent (basisIdem i) := by
  refine ⟨?_, fun h0 ↦ ?_, fun a b ha hb hab hadd ↦ ?_⟩
  · exact DiagJordan.ext (by ext j; simp)
  · have hi := congrArg (fun x : DiagJordan r ↦ x.toLp.ofLp i) h0
    simp at hi
  · have ha_idem : ∀ j, a.toLp.ofLp j = 0 ∨ a.toLp.ofLp j = 1 := fun j ↦ by
      have hj := congrArg (fun x : DiagJordan r ↦ x.toLp.ofLp j) ha.eq
      simp only [mul_toLp_apply] at hj
      have : a.toLp.ofLp j * (a.toLp.ofLp j - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]
    have hb_idem : ∀ j, b.toLp.ofLp j = 0 ∨ b.toLp.ofLp j = 1 := fun j ↦ by
      have hj := congrArg (fun x : DiagJordan r ↦ x.toLp.ofLp j) hb.eq
      simp only [mul_toLp_apply] at hj
      have : b.toLp.ofLp j * (b.toLp.ofLp j - 1) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]
    have hzero_other : ∀ j, j ≠ i → a.toLp.ofLp j = 0 ∧ b.toLp.ofLp j = 0 := fun j hji ↦ by
      have h0 : (if j = i then (1 : ℝ) else 0) = 0 := by simp [hji]
      have hsumj' := congrArg (fun x : DiagJordan r ↦ x.toLp.ofLp j) hadd
      simp only [add_toLp, PiLp.add_apply, basisIdem_apply, h0] at hsumj'
      rcases ha_idem j with ha0 | ha1 <;> rcases hb_idem j with hb0 | hb1 <;>
        exact ⟨by linarith, by linarith⟩
    have hab_i := congrArg (fun x : DiagJordan r ↦ x.toLp.ofLp i) hab
    simp only [mul_toLp_apply, zero_toLp, PiLp.zero_apply] at hab_i
    rcases mul_eq_zero.mp hab_i with hai0 | hbi0
    · left
      refine DiagJordan.ext (by
        ext j
        by_cases hj : j = i
        · subst hj; simpa using hai0
        · simpa using (hzero_other j hj).1)
    · right
      refine DiagJordan.ext (by
        ext j
        by_cases hj : j = i
        · subst hj; simpa using hbi0
        · simpa using (hzero_other j hj).2)

/-- The standard Jordan frame of length `r` on `DiagJordan r`. -/
def stdFrame (r : ℕ) : JordanFrame (DiagJordan r) r where
  idem := basisIdem
  isPrimitive := isPrimitiveIdempotent_basisIdem
  orthogonal i j hij := DiagJordan.ext (by
    ext k
    simp only [mul_toLp_apply, basisIdem_apply, zero_toLp, PiLp.zero_apply]
    split_ifs with h1 h2
    · exact absurd (h1.symm.trans h2) hij
    · ring
    · ring
    · ring)
  sum_eq_one := DiagJordan.ext (by
    ext k
    have hsum : ∀ (s : Finset (Fin r)) (f : Fin r → DiagJordan r),
        (∑ i ∈ s, f i).toLp.ofLp k = ∑ i ∈ s, (f i).toLp.ofLp k := fun s f ↦ by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, add_toLp, PiLp.add_apply, ih]
    rw [hsum]
    simp only [basisIdem_apply, one_toLp_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik; simp [Ne.symm hik]
    · intro hk; exact (hk (Finset.mem_univ k)).elim)

/-- The Jordan rank of `DiagJordan r` equals `r`. -/
@[simp]
theorem jordanRank_diagJordan (r : ℕ) : jordanRank (DiagJordan r) = r :=
  (jordanFrame_card_eq_rank (stdFrame r)).symm

/-- `DiagJordan r` carries the canonical trace inner product. -/
instance instIsCanonicalTraceInnerDiagJordan (r : ℕ) : IsCanonicalTraceInner (DiagJordan r) := by
  rw [isCanonicalTraceInner_iff_norm_primitive]
  intro c hc
  have hc_coord : ∀ j : Fin r, c.toLp.ofLp j = 0 ∨ c.toLp.ofLp j = 1 := fun j ↦ by
    have hj := congrArg (fun x : DiagJordan r ↦ x.toLp.ofLp j) hc.1.eq
    simp only [mul_toLp_apply] at hj
    have : c.toLp.ofLp j * (c.toLp.ofLp j - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]
  have hex : ∃ i : Fin r, c.toLp.ofLp i = 1 := by
    by_contra h
    push Not at h
    apply hc.2.1
    refine DiagJordan.ext (by ext j; exact (hc_coord j).resolve_right (h j))
  obtain ⟨i, hi⟩ := hex
  have hc_eq : c = basisIdem i := by
    have ha : IsIdempotentElem (basisIdem i) := (isPrimitiveIdempotent_basisIdem i).1
    let rem : DiagJordan r := c - basisIdem i
    have hrem_coord : ∀ j : Fin r,
        rem.toLp.ofLp j = if j = i then 0 else c.toLp.ofLp j := fun j ↦ by
      simp only [rem, sub_toLp, PiLp.sub_apply, basisIdem_apply]
      split_ifs with h
      · subst h; rw [hi, sub_self]
      · rw [sub_zero]
    have hrem_idem : IsIdempotentElem rem := DiagJordan.ext (by
      ext j
      simp only [mul_toLp_apply, hrem_coord]
      split_ifs
      · ring
      · rcases hc_coord j with h0 | h1
        · simp [h0]
        · simp [h1])
    have horth : basisIdem i * rem = 0 := DiagJordan.ext (by
      ext j
      simp only [mul_toLp_apply, basisIdem_apply, hrem_coord, zero_toLp, PiLp.zero_apply]
      split_ifs <;> ring)
    have hadd : basisIdem i + rem = c := add_sub_cancel _ _
    rcases hc.2.2 (basisIdem i) rem ha hrem_idem horth hadd with h0 | h0
    · exact absurd h0 (isPrimitiveIdempotent_basisIdem i).2.1
    · rw [← hadd, h0, add_zero]
  rw [hc_eq]
  have hsq : ‖basisIdem i‖ ^ 2 = 1 := by
    change ‖(basisIdem i).toLp‖ ^ 2 = 1
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi'; exact (hi' (Finset.mem_univ i)).elim
  nlinarith [norm_nonneg (basisIdem i)]

end DiagJordan

end ConcreteModels

end CommJordan
