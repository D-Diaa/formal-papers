module

public import PaperLib.GroupTheory.GeometricHyperbolic.PropertyTRigidity
public import PaperLib.GroupTheory.AsymptoticRigidity.ShalomProductVanish
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.GroupTheory.Finiteness

/-!
# Guichardet's Equivalence and Shalom's Harmonic Cocycle Criterion

This module proves Guichardet's rigidity equivalence `(T) ↔ (FH)` for finitely generated discrete
groups and Shalom's harmonic $1$-cocycle characterization of Kazhdan's Property $(\mathrm{T})$ and
Serre's Property $(\mathrm{FH})$ under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* `Group.IsHarmonicCocycle`: a map `c : G → E` is harmonic relative to `gen : α → G` when
  `∑ a : α, c (gen a) = 0`.
* `Group.HasPropertyFH.eq_zero_of_isHarmonicCocycle`,
  `Group.HasPropertyT.eq_zero_of_isHarmonicCocycle`: every harmonic linear-isometric $1$-cocycle
  over a generating family vanishes when `G` has Property $(\mathrm{FH})$ or $(\mathrm{T})$.
* `Group.hasPropertyT_of_forall_isHarmonicCocycle_eq_zero`: Shalom's converse via the spectral-gap
  Laplacian on a Hilbert direct sum, the Hilbert ultraproduct construction, and orthogonal
  projection onto the orthogonal complement of closed coboundaries in `PiLp 2`.
* `Group.hasPropertyT_iff_forall_isHarmonicCocycle_eq_zero`,
  `Group.hasPropertyFH_iff_forall_isHarmonicCocycle_eq_zero`,
  `Group.hasPropertyT_iff_forall_isHarmonicCocycle_finset`: full harmonic-cocycle
  characterizations of Properties $(\mathrm{T})$ and $(\mathrm{FH})$.
* `Group.HasPropertyFH.hasPropertyT`, `Group.hasPropertyT_iff_hasPropertyFH`: Guichardet's
  rigidity theorem `(FH) ⟹ (T)` and the Delorme--Guichardet equivalence for finitely generated
  groups.
* Non-vacuity and sharpness witnesses for `Multiplicative ℤ`, finite groups, and `Equiv.Perm Bool`.

## Main declarations

* `Group.IsHarmonicCocycle`, `Group.isHarmonicCocycle_def`, `Group.isHarmonicCocycle_iff`.
* `Group.HasPropertyFH.eq_zero_of_isHarmonicCocycle`,
  `Group.HasPropertyT.eq_zero_of_isHarmonicCocycle`.
* `Group.hasPropertyT_of_forall_isHarmonicCocycle_eq_zero`,
  `Group.hasPropertyT_iff_forall_isHarmonicCocycle_eq_zero`,
  `Group.hasPropertyFH_iff_forall_isHarmonicCocycle_eq_zero`,
  `Group.hasPropertyT_iff_forall_isHarmonicCocycle_finset`.
* `Group.HasPropertyFH.hasPropertyT`, `Group.hasPropertyT_iff_hasPropertyFH`.
* `Group.exists_nonzero_harmonicCocycle_multiplicative_int`,
  `Group.not_hasPropertyT_multiplicative_int_via_harmonicCocycle`,
  `Group.forall_isHarmonicCocycle_eq_zero_of_finite`,
  `Group.hasPropertyT_perm_bool_via_harmonicCocycle`.
-/

public section

noncomputable section

open Filter Topology
open scoped BigOperators RealInnerProductSpace

universe u

namespace Group

/-! ### Harmonic 1-Cocycles and Vanishing under Property (FH) / Property (T) -/

section HarmonicCocycle

/-- A map `c : G → E` is **harmonic** with respect to a finite family `gen : α → G` if the sum
of its values along `gen` vanishes: `∑ a : α, c (gen a) = 0`. -/
@[expose]
def IsHarmonicCocycle {G α E : Type*} [Fintype α] [AddCommMonoid E]
    (gen : α → G) (c : G → E) : Prop :=
  ∑ a : α, c (gen a) = 0

/-- Definitional unfolding of `Group.IsHarmonicCocycle`. -/
theorem isHarmonicCocycle_def {G α E : Type*} [Fintype α] [AddCommMonoid E]
    (gen : α → G) (c : G → E) :
    IsHarmonicCocycle gen c = (∑ a : α, c (gen a) = 0) := rfl

/-- Unfolding characterization of `Group.IsHarmonicCocycle`. -/
@[simp, grind =]
theorem isHarmonicCocycle_iff {G α E : Type*} [Fintype α] [AddCommMonoid E]
    {gen : α → G} {c : G → E} :
    IsHarmonicCocycle gen c ↔ ∑ a : α, c (gen a) = 0 := Iff.rfl

private lemma isLinearIsometricCocycle_eq_zero_of_gen {G α E : Type*} [Group G]
    [SeminormedAddCommGroup E] [Module ℝ E] {gen : α → G}
    (hgen : Subgroup.closure (Set.range gen) = ⊤) {π : G →* (E ≃ₗᵢ[ℝ] E)} {c : G → E}
    (hc : IsLinearIsometricCocycle π c) (hc_gen : ∀ a : α, c (gen a) = 0) : c = 0 := by
  suffices ∀ g : G, c g = 0 from funext this
  intro g
  have hg : g ∈ Subgroup.closure (Set.range gen) := by rw [hgen]; trivial
  refine Subgroup.closure_induction ?_ hc.map_one ?_ ?_ hg
  · rintro _ ⟨a, rfl⟩; exact hc_gen a
  · intro x y _ _ hx hy
    rw [isLinearIsometricCocycle_iff.mp hc x y, hx, hy, map_zero, add_zero]
  · intro x _ hx
    have h1 := hc.apply_inv_mul x 1
    rw [mul_one, hc.map_one, hx, sub_zero, map_zero] at h1
    exact h1

/-- If `G : Type u` has Serre's Property $(\mathrm{FH})$, then every harmonic linear-isometric
$1$-cocycle with respect to a generating family `gen : α → G` vanishes identically. -/
theorem HasPropertyFH.eq_zero_of_isHarmonicCocycle {G : Type u} {α : Type*}
    [Group G] [Fintype α] (hG : HasPropertyFH.{u} G) {gen : α → G}
    (hgen : Subgroup.closure (Set.range gen) = ⊤) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {π : G →* (H ≃ₗᵢ[ℝ] H)} {c : G → H}
    (hc : IsLinearIsometricCocycle π c) (hharm : IsHarmonicCocycle gen c) : c = 0 := by
  obtain ⟨v, hv⟩ := hasPropertyFH_iff.mp hG H π c hc
  have hcv : ∀ g : G, c g = v - π g v := fun g ↦ eq_sub_of_add_eq' (hv g)
  have hnorm_inner : ∀ a : α, ‖c (gen a)‖ ^ 2 = 2 * ⟪c (gen a), v⟫ := fun a ↦ by
    rw [hcv (gen a), norm_sub_sq_real, (π (gen a)).norm_map, inner_sub_left,
      real_inner_self_eq_norm_sq, real_inner_comm v (π (gen a) v)]
    ring
  have hsum_zero : ∑ a : α, ‖c (gen a)‖ ^ 2 = 0 := by
    calc ∑ a : α, ‖c (gen a)‖ ^ 2
        = ∑ a : α, 2 * ⟪c (gen a), v⟫ := Finset.sum_congr rfl fun a _ ↦ hnorm_inner a
      _ = 2 * ∑ a : α, ⟪c (gen a), v⟫ := by rw [← Finset.mul_sum]
      _ = 2 * ⟪∑ a : α, c (gen a), v⟫ := by rw [sum_inner]
      _ = 0 := by rw [isHarmonicCocycle_iff.mp hharm, inner_zero_left, mul_zero]
  have hc_gen : ∀ a : α, c (gen a) = 0 := fun a ↦ by
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
      hsum_zero a (Finset.mem_univ a)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  exact isLinearIsometricCocycle_eq_zero_of_gen hgen hc hc_gen

/-- If `G : Type u` has Kazhdan's Property $(\mathrm{T})$, then every harmonic linear-isometric
$1$-cocycle with respect to a generating family `gen : α → G` vanishes identically. -/
theorem HasPropertyT.eq_zero_of_isHarmonicCocycle {G : Type u} {α : Type*}
    [Group G] [Fintype α] (hG : HasPropertyT G) {gen : α → G}
    (hgen : Subgroup.closure (Set.range gen) = ⊤) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {π : G →* (H ≃ₗᵢ[ℝ] H)} {c : G → H}
    (hc : IsLinearIsometricCocycle π c) (hharm : IsHarmonicCocycle gen c) : c = 0 :=
  hG.hasPropertyFH.eq_zero_of_isHarmonicCocycle hgen hc hharm

end HarmonicCocycle

/-! ### Ultraproduct and Spectral-Gap Converse (Shalom's Theorem) -/

section UltraproductConverse

private lemma linearIsometryEquiv_mul_apply {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (U V : ℋ ≃ₗᵢ[ℝ] ℋ) (x : ℋ) : (U * V) x = U (V x) := rfl

private lemma linearIsometryEquiv_one_apply {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (x : ℋ) : (1 : ℋ ≃ₗᵢ[ℝ] ℋ) x = x := rfl

/-- Bounded sequences in a normed group `E : Type u`, remaining in universe `u`. -/
@[ext]
private structure UltraSeq (E : Type u) [NormedAddCommGroup E] where
  seq : ℕ → E
  bdd : ∃ C : ℝ, ∀ n : ℕ, ‖seq n‖ ≤ C

private def ultraSeqAdd {E : Type u} [NormedAddCommGroup E] (x y : UltraSeq E) : UltraSeq E :=
  ⟨fun n ↦ x.seq n + y.seq n, by
    obtain ⟨Cx, hCx⟩ := x.bdd; obtain ⟨Cy, hCy⟩ := y.bdd
    exact ⟨Cx + Cy, fun n ↦ (norm_add_le _ _).trans (add_le_add (hCx n) (hCy n))⟩⟩

private def ultraSeqZero {E : Type u} [NormedAddCommGroup E] : UltraSeq E :=
  ⟨fun _ ↦ 0, ⟨0, fun _ ↦ by simp⟩⟩

private def ultraSeqNeg {E : Type u} [NormedAddCommGroup E] (x : UltraSeq E) : UltraSeq E :=
  ⟨fun n ↦ -x.seq n, by
    obtain ⟨Cx, hCx⟩ := x.bdd; exact ⟨Cx, fun n ↦ by simpa using hCx n⟩⟩

private def ultraSeqSub {E : Type u} [NormedAddCommGroup E] (x y : UltraSeq E) : UltraSeq E :=
  ⟨fun n ↦ x.seq n - y.seq n, by
    obtain ⟨Cx, hCx⟩ := x.bdd; obtain ⟨Cy, hCy⟩ := y.bdd
    exact ⟨Cx + Cy, fun n ↦ (norm_sub_le _ _).trans (add_le_add (hCx n) (hCy n))⟩⟩

private def ultraSeqSMul {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (x : UltraSeq E) : UltraSeq E :=
  ⟨fun n ↦ r • x.seq n, by
    obtain ⟨Cx, hCx⟩ := x.bdd
    exact ⟨|r| * Cx, fun n ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCx n) (abs_nonneg r)⟩⟩

private instance instZeroUltraSeq {E : Type u} [NormedAddCommGroup E] : Zero (UltraSeq E) :=
  ⟨ultraSeqZero⟩

private instance instAddUltraSeq {E : Type u} [NormedAddCommGroup E] : Add (UltraSeq E) :=
  ⟨ultraSeqAdd⟩

private instance instNegUltraSeq {E : Type u} [NormedAddCommGroup E] : Neg (UltraSeq E) :=
  ⟨ultraSeqNeg⟩

private instance instSubUltraSeq {E : Type u} [NormedAddCommGroup E] : Sub (UltraSeq E) :=
  ⟨ultraSeqSub⟩

private instance instAddCommGroupUltraSeq {E : Type u} [NormedAddCommGroup E] :
    AddCommGroup (UltraSeq E) where
  add := ultraSeqAdd
  zero := ultraSeqZero
  neg := ultraSeqNeg
  sub := ultraSeqSub
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := UltraSeq.ext (funext fun _ ↦ add_assoc _ _ _)
  zero_add _ := UltraSeq.ext (funext fun _ ↦ zero_add _)
  add_zero _ := UltraSeq.ext (funext fun _ ↦ add_zero _)
  neg_add_cancel _ := UltraSeq.ext (funext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := UltraSeq.ext (funext fun _ ↦ add_comm _ _)
  sub_eq_add_neg _ _ := UltraSeq.ext (funext fun _ ↦ sub_eq_add_neg _ _)

private instance instModuleUltraSeq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Module ℝ (UltraSeq E) where
  smul := ultraSeqSMul
  one_smul _ := UltraSeq.ext (funext fun _ ↦ one_smul ℝ _)
  mul_smul _ _ _ := UltraSeq.ext (funext fun _ ↦ mul_smul _ _ _)
  smul_zero _ := UltraSeq.ext (funext fun _ ↦ smul_zero _)
  smul_add _ _ _ := UltraSeq.ext (funext fun _ ↦ smul_add _ _ _)
  add_smul _ _ _ := UltraSeq.ext (funext fun _ ↦ add_smul _ _ _)
  zero_smul _ := UltraSeq.ext (funext fun _ ↦ zero_smul ℝ _)

private lemma ultraSeq_tendsto_limUnder {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, |f n| ≤ C)
    (𝒰 : Ultrafilter ℕ) :
    Tendsto f 𝒰 (𝓝 (limUnder 𝒰 f)) := by
  have hmem : ∀ n, f n ∈ Set.Icc (-C) C := fun n ↦ abs_le.mp (hf n)
  have hle : (𝒰.map f : Filter ℝ) ≤ 𝓟 (Set.Icc (-C) C) := by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.mpr (Filter.Eventually.of_forall hmem)
  obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds (𝒰.map f) hle
  exact tendsto_nhds_limUnder ⟨x, hx⟩

private lemma ultraSeq_limUnder_add {f g : ℕ → ℝ} {Cf Cg : ℝ}
    (hf : ∀ n, |f n| ≤ Cf) (hg : ∀ n, |g n| ≤ Cg) (𝒰 : Ultrafilter ℕ) :
    limUnder 𝒰 (fun n ↦ f n + g n) = limUnder 𝒰 f + limUnder 𝒰 g :=
  ((ultraSeq_tendsto_limUnder hf 𝒰).add (ultraSeq_tendsto_limUnder hg 𝒰)).limUnder_eq

private lemma ultraSeq_limUnder_mul_const (r : ℝ) {f : ℕ → ℝ} {Cf : ℝ}
    (hf : ∀ n, |f n| ≤ Cf) (𝒰 : Ultrafilter ℕ) :
    limUnder 𝒰 (fun n ↦ r * f n) = r * limUnder 𝒰 f :=
  ((tendsto_const_nhds.mul (ultraSeq_tendsto_limUnder hf 𝒰))).limUnder_eq

private lemma ultraSeq_limUnder_nonneg {f : ℕ → ℝ} {Cf : ℝ}
    (hf : ∀ n, |f n| ≤ Cf) (hpos : ∀ n, 0 ≤ f n) (𝒰 : Ultrafilter ℕ) :
    0 ≤ limUnder 𝒰 f :=
  ge_of_tendsto (ultraSeq_tendsto_limUnder hf 𝒰) (Eventually.of_forall hpos)

private lemma sum_range_sub_eq (f : ℕ → ℝ) (N : ℕ) :
    ∑ k ∈ Finset.range N, (f k - f (k + 1)) = f 0 - f N := by
  induction N with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

/-- Step 1: produce a sequence of vectors in `E` with unit Dirichlet energy on `gen` and
vanishing discrete Laplacian norm, using the spectral gap of the averaging operator. -/
private lemma exists_almost_harmonic_seq_of_rep {G : Type u} {α : Type*}
    [Group G] [Fintype α] [Nonempty α] (gen : α → G) (inv : α ≃ α)
    (hinv : ∀ a : α, gen (inv a) = (gen a)⁻¹)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (reg : G →* (E ≃ₗᵢ[ℝ] E))
    (hreg_inv : ∀ v : E, (∀ g : G, reg g v = v) → v = 0)
    (hξ : ∀ n : ℕ, ∃ ξ : E, ‖ξ‖ = 1 ∧ ∀ a : α, ‖reg (gen a) ξ - ξ‖ < 1 / ((n : ℝ) + 1)) :
    ∃ vn : ℕ → E,
      (∀ n : ℕ, ∑ a : α, ‖reg (gen a) (vn n) - vn n‖ ^ 2 = 1) ∧
      (∀ n : ℕ, ‖∑ a : α, (vn n - reg (gen a) (vn n))‖ ^ 2 < 1 / ((n : ℝ) + 1)) := by
  let N : ℝ := (Fintype.card α : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let L : E →L[ℝ] E :=
    ∑ a : α, (ContinuousLinearMap.id ℝ E -
      (reg (gen a)).toContinuousLinearEquiv.toContinuousLinearMap)
  have hL_apply : ∀ v : E, L v = ∑ a : α, (v - reg (gen a) v) := fun v ↦ by
    dsimp [L]
    rw [sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hL_sa : ∀ x y : E, ⟪L x, y⟫ = ⟪x, L y⟫ := fun x y ↦ by
    rw [hL_apply, hL_apply, sum_inner, inner_sum]
    have h1 : ∑ a : α, ⟪x - reg (gen a) x, y⟫ =
        ∑ a : α, ⟪x, y - reg (gen (inv a)) y⟫ :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [inner_sub_left, inner_sub_right, hinv a,
          Group.BurgerMozes.orth_inner_symm reg (gen a) x y]
    rw [h1]
    exact Fintype.sum_equiv inv (fun a ↦ ⟪x, y - reg (gen (inv a)) y⟫)
      (fun a ↦ ⟪x, y - reg (gen a) y⟫) fun _ ↦ rfl
  have hL_inner : ∀ v : E, 2 * ⟪L v, v⟫ = ∑ a : α, ‖reg (gen a) v - v‖ ^ 2 := fun v ↦ by
    rw [hL_apply, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [norm_sub_sq_real, (reg (gen a)).norm_map, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm v (reg (gen a) v)]
    ring
  have hL_norm_sq : ∀ v : E, ‖L v‖ ^ 2 ≤ 2 * N * ⟪L v, v⟫ := fun v ↦ by
    have h1 : ‖L v‖ ≤ ∑ a : α, ‖reg (gen a) v - v‖ := by
      rw [hL_apply]
      calc ‖∑ a : α, (v - reg (gen a) v)‖
          ≤ ∑ a : α, ‖v - reg (gen a) v‖ := norm_sum_le Finset.univ _
        _ = ∑ a : α, ‖reg (gen a) v - v‖ :=
            Finset.sum_congr rfl fun a _ ↦ norm_sub_rev _ _
    have h2 : (∑ a : α, ‖reg (gen a) v - v‖) ^ 2 ≤ N * ∑ a : α, ‖reg (gen a) v - v‖ ^ 2 := by
      simpa [N] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ ↦ (1 : ℝ)) (fun a ↦ ‖reg (gen a) v - v‖)
    rw [← hL_inner v] at h2
    have h3 : ‖L v‖ ^ 2 ≤ (∑ a : α, ‖reg (gen a) v - v‖) ^ 2 := by
      nlinarith [norm_nonneg (L v)]
    linarith
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / (4 * N)) • L
  have hIA : ContinuousLinearMap.id ℝ E - A = (1 / (4 * N)) • L := by
    dsimp [A]; abel
  have hIA_apply : ∀ v : E, (ContinuousLinearMap.id ℝ E - A) v = (1 / (4 * N)) • L v :=
    fun v ↦ by rw [hIA]; rfl
  have hA_sa : ∀ x y : E, ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y ↦ by
    change ⟪x - (1 / (4 * N)) • L x, y⟫ = ⟪x, y - (1 / (4 * N)) • L y⟫
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial,
      hL_sa]
  have hIA_sa : ∀ x y : E, ⟪(ContinuousLinearMap.id ℝ E - A) x, y⟫ =
      ⟪x, (ContinuousLinearMap.id ℝ E - A) y⟫ := fun x y ↦ by
    change ⟪x - A x, y⟫ = ⟪x, y - A y⟫
    rw [inner_sub_left, inner_sub_right, hA_sa]
  have hIA_nonneg : ∀ v : E, 0 ≤ ⟪(ContinuousLinearMap.id ℝ E - A) v, v⟫ := fun v ↦ by
    rw [hIA_apply, inner_smul_left, conj_trivial]
    have h2 : 0 ≤ 2 * ⟪L v, v⟫ := by
      rw [hL_inner v]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    exact mul_nonneg (by positivity) (by linarith)
  have hIA_norm_sq : ∀ v : E,
      ‖(ContinuousLinearMap.id ℝ E - A) v‖ ^ 2 ≤
        (1 / 2 : ℝ) * ⟪(ContinuousLinearMap.id ℝ E - A) v, v⟫ := fun v ↦ by
    rw [hIA_apply, norm_smul, Real.norm_of_nonneg (by positivity),
      mul_pow, inner_smul_left, conj_trivial]
    have h1 := hL_norm_sq v
    calc (1 / (4 * N)) ^ 2 * ‖L v‖ ^ 2
        ≤ (1 / (4 * N)) ^ 2 * (2 * N * ⟪L v, v⟫) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / (8 * N)) * ⟪L v, v⟫ := by field_simp; ring
      _ = (1 / 2 : ℝ) * ((1 / (4 * N)) * ⟪L v, v⟫) := by ring
  have hA_pos : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪A v, v⟫ := fun v ↦ by
    have hLle : ⟪L v, v⟫ ≤ 2 * N * ‖v‖ ^ 2 := by
      have hsum : ∑ a : α, ‖reg (gen a) v - v‖ ^ 2 ≤ ∑ _a : α, 4 * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun a _ ↦ by
          have hd : ‖reg (gen a) v - v‖ ≤ 2 * ‖v‖ := by
            calc ‖reg (gen a) v - v‖ ≤ ‖reg (gen a) v‖ + ‖v‖ := norm_sub_le _ _
              _ = 2 * ‖v‖ := by rw [(reg (gen a)).norm_map]; ring
          nlinarith [norm_nonneg (reg (gen a) v - v), norm_nonneg v]
      rw [← hL_inner v, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
      linarith
    have h1 : ⟪A v, v⟫ = ‖v‖ ^ 2 - (1 / (4 * N)) * ⟪L v, v⟫ := by
      change ⟪v - (1 / (4 * N)) • L v, v⟫ = _
      rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    rw [h1]
    have h2 : (1 / (4 * N)) * ⟪L v, v⟫ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      calc (1 / (4 * N)) * ⟪L v, v⟫
          ≤ (1 / (4 * N)) * (2 * N * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hLle (by positivity)
        _ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by field_simp; ring
    linarith
  have hA_norm : ‖A‖ ≤ 1 := by
    have hA_apply : ∀ v : E, A v = (3 / 4 : ℝ) • v +
        (1 / (4 * N)) • ∑ a : α, reg (gen a) v := fun v ↦ by
      change v - (1 / (4 * N)) • L v = _
      rw [hL_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub]
      have hcard : Fintype.card α • v = N • v := by rw [Nat.cast_smul_eq_nsmul]
      rw [hcard, smul_smul]
      have h4 : (1 / (4 * N)) * N = 1 / 4 := by field_simp
      rw [h4]; module
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [hA_apply]
    have hsum : ‖∑ a : α, reg (gen a) v‖ ≤ N * ‖v‖ := by
      calc ‖∑ a : α, reg (gen a) v‖ ≤ ∑ a : α, ‖reg (gen a) v‖ := norm_sum_le Finset.univ _
        _ = ∑ _a : α, ‖v‖ := Finset.sum_congr rfl fun a _ ↦ (reg (gen a)).norm_map v
        _ = N * ‖v‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc ‖(3 / 4 : ℝ) • v + (1 / (4 * N)) • ∑ a : α, reg (gen a) v‖
        ≤ ‖(3 / 4 : ℝ) • v‖ + ‖(1 / (4 * N)) • ∑ a : α, reg (gen a) v‖ := norm_add_le _ _
      _ = (3 / 4) * ‖v‖ + (1 / (4 * N)) * ‖∑ a : α, reg (gen a) v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
            Real.norm_of_nonneg (by positivity)]
      _ ≤ (3 / 4) * ‖v‖ + (1 / (4 * N)) * (N * ‖v‖) := by gcongr
      _ = 1 * ‖v‖ := by field_simp; ring
  have hker_IA : ∀ v : E, (ContinuousLinearMap.id ℝ E - A) v = 0 → v = 0 := fun v hv ↦ by
    have hLv : ⟪L v, v⟫ = 0 := by
      have h0 : ⟪(ContinuousLinearMap.id ℝ E - A) v, v⟫ = 0 := by rw [hv, inner_zero_left]
      rw [hIA_apply, inner_smul_left, conj_trivial] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    have hgen_fix : ∀ a : α, reg (gen a) v = v := fun a ↦ by
      have hsum : ∑ b : α, ‖reg (gen b) v - v‖ ^ 2 = 0 := by rw [← hL_inner v, hLv, mul_zero]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
        hsum a (Finset.mem_univ a)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have hG_fix : ∀ g : G, reg g v = v := fun g ↦ by
      have hg : g ∈ Subgroup.closure (Set.range gen) := by rw [hgen]; trivial
      refine Subgroup.closure_induction ?_ (by simp)
        (fun x y _ _ hx hy ↦ by rw [map_mul, linearIsometryEquiv_mul_apply, hy, hx])
        (fun x _ hx ↦ by
          have := congrArg (reg x⁻¹) hx
          rw [← linearIsometryEquiv_mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
          exact this.symm) hg
      rintro _ ⟨a, rfl⟩; exact hgen_fix a
    exact hreg_inv v hG_fix
  have henergy : ∀ y : E,
      2 * ‖(ContinuousLinearMap.id ℝ E - A) y‖ ^ 2 ≤ ‖y‖ ^ 2 - ‖A y‖ ^ 2 ∧
      ‖y‖ ^ 2 - ‖A y‖ ^ 2 ≤ 2 * ⟪(ContinuousLinearMap.id ℝ E - A) y, y⟫ := fun y ↦ by
    have hdiff : ‖y‖ ^ 2 - ‖A y‖ ^ 2 =
        2 * ⟪(ContinuousLinearMap.id ℝ E - A) y, y⟫ -
          ‖(ContinuousLinearMap.id ℝ E - A) y‖ ^ 2 := by
      have h1 : ‖(ContinuousLinearMap.id ℝ E - A) y‖ ^ 2 =
          ‖y‖ ^ 2 - 2 * ⟪y, A y⟫ + ‖A y‖ ^ 2 := norm_sub_sq_real y (A y)
      have h2 : ⟪(ContinuousLinearMap.id ℝ E - A) y, y⟫ = ‖y‖ ^ 2 - ⟪A y, y⟫ := by
        change ⟪y - A y, y⟫ = _; rw [inner_sub_left, real_inner_self_eq_norm_sq]
      rw [real_inner_comm (A y) y] at h1
      linarith
    have hle := hIA_norm_sq y
    constructor <;> linarith [sq_nonneg ‖(ContinuousLinearMap.id ℝ E - A) y‖]
  have hAk_tendsto : ∀ v : E, Tendsto (fun k : ℕ ↦ ‖(A ^ k) v‖) atTop (𝓝 0) := by
    have hdense := Group.BurgerMozes.dense_range_of_selfAdjoint_inj
      (ContinuousLinearMap.id ℝ E - A) hIA_sa hker_IA
    have hrange : ∀ x : E,
        Tendsto (fun k : ℕ ↦ ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖) atTop (𝓝 0) := by
      intro x
      have hsum :
          Summable (fun k : ℕ ↦ ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ ^ 2) := by
        refine summable_of_sum_range_le (c := ‖x‖ ^ 2 / 2) (fun _ ↦ sq_nonneg _) fun M ↦ ?_
        have hstep : ∀ k : ℕ, 2 * ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ ^ 2 ≤
            ‖(A ^ k) x‖ ^ 2 - ‖(A ^ (k + 1)) x‖ ^ 2 := fun k ↦ by
          have hcomm : (A ^ k) ((ContinuousLinearMap.id ℝ E - A) x) =
              (ContinuousLinearMap.id ℝ E - A) ((A ^ k) x) := by
            change (A ^ k) (x - A x) = (A ^ k) x - A ((A ^ k) x)
            rw [map_sub]; congr 1
            change ((A ^ k) * A) x = (A * (A ^ k)) x
            rw [Commute.pow_self A k]
          have hsucc : (A ^ (k + 1)) x = A ((A ^ k) x) := by rw [pow_succ']; rfl
          rw [hcomm, hsucc]
          exact (henergy ((A ^ k) x)).1
        have htel : ∑ k ∈ Finset.range M, (‖(A ^ k) x‖ ^ 2 - ‖(A ^ (k + 1)) x‖ ^ 2) =
            ‖x‖ ^ 2 - ‖(A ^ M) x‖ ^ 2 := by
          simpa using sum_range_sub_eq (fun k ↦ ‖(A ^ k) x‖ ^ 2) M
        have hle2 : 2 * ∑ k ∈ Finset.range M,
              ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ ^ 2 ≤
            ‖x‖ ^ 2 - ‖(A ^ M) x‖ ^ 2 := by
          rw [Finset.mul_sum, ← htel]
          exact Finset.sum_le_sum fun k _ ↦ hstep k
        nlinarith [sq_nonneg ‖(A ^ M) x‖]
      have hsq0 := hsum.tendsto_atTop_zero
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    intro v
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u, ⟨x, rfl⟩, hux⟩ := Metric.mem_closure_iff.mp (hdense v) (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hux
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (hrange x)) (ε / 2) (half_pos hε)
    refine ⟨M, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hAk_norm : ‖A ^ k‖ ≤ 1 := Group.BurgerMozes.opNorm_pow_le_one hA_norm k
    have h1 : ‖(A ^ k) (v - (ContinuousLinearMap.id ℝ E - A) x)‖ < ε / 2 := by
      calc ‖(A ^ k) (v - (ContinuousLinearMap.id ℝ E - A) x)‖
          ≤ ‖A ^ k‖ * ‖v - (ContinuousLinearMap.id ℝ E - A) x‖ := (A ^ k).le_opNorm _
        _ ≤ 1 * ‖v - (ContinuousLinearMap.id ℝ E - A) x‖ :=
            mul_le_mul_of_nonneg_right hAk_norm (norm_nonneg _)
        _ < ε / 2 := by simpa using hux
    have h2 : ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ < ε / 2 := by
      have := hM k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    calc ‖(A ^ k) v‖ = ‖(A ^ k) (v - (ContinuousLinearMap.id ℝ E - A) x) +
          (A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖(A ^ k) (v - (ContinuousLinearMap.id ℝ E - A) x)‖ +
          ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hseq : ∀ n : ℕ, ∃ v : E,
      (∑ a : α, ‖reg (gen a) v - v‖ ^ 2 = 1) ∧ ‖L v‖ ^ 2 < 1 / ((n : ℝ) + 1) := fun n ↦ by
    let δ : ℝ := 1 / (2 * N * ((n : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min one_pos hδ_pos)
    obtain ⟨ξ, hξ_norm, hξ_diff⟩ := hξ m
    let bseq : ℕ → ℝ := fun k ↦ ⟪(ContinuousLinearMap.id ℝ E - A) ((A ^ k) ξ), (A ^ k) ξ⟫
    have hb0 : bseq 0 < δ / 4 := by
      have h1 : bseq 0 = (1 / (8 * N)) * ∑ a : α, ‖reg (gen a) ξ - ξ‖ ^ 2 := by
        change ⟪(ContinuousLinearMap.id ℝ E - A) ξ, ξ⟫ = _
        rw [hIA_apply, inner_smul_left, conj_trivial, ← hL_inner ξ]
        field_simp; ring
      rw [h1]
      have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hm_le1 : 1 / ((m : ℝ) + 1) ≤ 1 := (hm.trans_le (min_le_left _ _)).le
      have hm_ltδ : 1 / ((m : ℝ) + 1) < δ := hm.trans_le (min_le_right _ _)
      have hsum : ∑ a : α, ‖reg (gen a) ξ - ξ‖ ^ 2 ≤ N * (1 / ((m : ℝ) + 1)) := by
        calc ∑ a : α, ‖reg (gen a) ξ - ξ‖ ^ 2
            ≤ ∑ _a : α, (1 / ((m : ℝ) + 1)) ^ 2 := Finset.sum_le_sum fun a _ ↦ by
                have ha := (hξ_diff a).le
                nlinarith [norm_nonneg (reg (gen a) ξ - ξ)]
          _ = N * (1 / ((m : ℝ) + 1)) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ N * (1 / ((m : ℝ) + 1)) := by
              have hsq_le : (1 / ((m : ℝ) + 1)) ^ 2 ≤ 1 / ((m : ℝ) + 1) := by nlinarith
              exact mul_le_mul_of_nonneg_left hsq_le hN_pos.le
      calc (1 / (8 * N)) * ∑ a : α, ‖reg (gen a) ξ - ξ‖ ^ 2
          ≤ (1 / (8 * N)) * (N * (1 / ((m : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (1 / 8) * (1 / ((m : ℝ) + 1)) := by field_simp
        _ < (1 / 8) * δ := mul_lt_mul_of_pos_left hm_ltδ (by norm_num)
        _ < δ / 4 := by linarith
    have hb_step : ∀ k : ℕ, ‖(ContinuousLinearMap.id ℝ E - A) ((A ^ k) ξ)‖ ^ 2 ≤
        bseq k - bseq (k + 1) := fun k ↦ by
      let z := (A ^ k) ξ
      have hsucc : (A ^ (k + 1)) ξ = A z := by rw [pow_succ']; rfl
      have hcomm : (ContinuousLinearMap.id ℝ E - A) (A z) =
          A ((ContinuousLinearMap.id ℝ E - A) z) := by
        change A z - A (A z) = A (z - A z); rw [map_sub]
      change ‖(ContinuousLinearMap.id ℝ E - A) z‖ ^ 2 ≤
        ⟪(ContinuousLinearMap.id ℝ E - A) z, z⟫ -
          ⟪(ContinuousLinearMap.id ℝ E - A) ((A ^ (k + 1)) ξ), (A ^ (k + 1)) ξ⟫
      rw [hsucc, hcomm, hA_sa ((ContinuousLinearMap.id ℝ E - A) z), ← inner_sub_right]
      have hsub : z - A (A z) = (ContinuousLinearMap.id ℝ E - A) z +
          A ((ContinuousLinearMap.id ℝ E - A) z) := by
        change z - A (A z) = (z - A z) + A (z - A z); rw [map_sub]; abel
      rw [hsub, inner_add_right, real_inner_self_eq_norm_sq,
        real_inner_comm (A ((ContinuousLinearMap.id ℝ E - A) z))]
      have hpos := hA_pos ((ContinuousLinearMap.id ℝ E - A) z)
      nlinarith [sq_nonneg ‖(ContinuousLinearMap.id ℝ E - A) z‖]
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp (hAk_tendsto ξ)) (1 / 2) (by norm_num)
    have hAN : ‖(A ^ M) ξ‖ < 1 / 2 := by
      have := hM M le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    have hsum_gt : (1 / 4 : ℝ) < ∑ k ∈ Finset.range M, bseq k := by
      have htel : ‖ξ‖ ^ 2 - ‖(A ^ M) ξ‖ ^ 2 =
          ∑ k ∈ Finset.range M, (‖(A ^ k) ξ‖ ^ 2 - ‖(A ^ (k + 1)) ξ‖ ^ 2) := by
        simpa using (sum_range_sub_eq (fun k ↦ ‖(A ^ k) ξ‖ ^ 2) M).symm
      have hle : ‖ξ‖ ^ 2 - ‖(A ^ M) ξ‖ ^ 2 ≤ 2 * ∑ k ∈ Finset.range M, bseq k := by
        rw [htel, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ by
          have hsucc : (A ^ (k + 1)) ξ = A ((A ^ k) ξ) := by rw [pow_succ']; rfl
          rw [hsucc]
          exact (henergy ((A ^ k) ξ)).2
      rw [hξ_norm] at hle
      nlinarith [norm_nonneg ((A ^ M) ξ)]
    have hex_k : ∃ k ∈ Finset.range M, bseq k - bseq (k + 1) < δ * bseq k := by
      by_contra hall
      push Not at hall
      have hsum_le : δ * ∑ k ∈ Finset.range M, bseq k ≤ bseq 0 - bseq M := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ Finset.range M, δ * bseq k
            ≤ ∑ k ∈ Finset.range M, (bseq k - bseq (k + 1)) := Finset.sum_le_sum hall
          _ = bseq 0 - bseq M := sum_range_sub_eq bseq M
      have hbM_nonneg : 0 ≤ bseq M := hIA_nonneg _
      nlinarith
    obtain ⟨k, -, hk⟩ := hex_k
    let z : E := (A ^ k) ξ
    have hz_ne : z ≠ 0 := by
      have hA_inj : ∀ u : E, A u = 0 → u = 0 := fun u hu ↦ by
        have h1 := hA_pos u
        rw [hu, inner_zero_left] at h1
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
      have hAk_inj : ∀ j (u : E), (A ^ j) u = 0 → u = 0 := fun j ↦ by
        induction j with
        | zero => intro u hu; exact hu
        | succ j ih =>
          intro u hu
          rw [pow_succ'] at hu
          exact ih u (hA_inj _ hu)
      intro hz0
      have hξ0 := hAk_inj k ξ hz0
      rw [hξ0, norm_zero] at hξ_norm
      norm_num at hξ_norm
    have hbk_pos : 0 < bseq k := by
      have h1 : (ContinuousLinearMap.id ℝ E - A) z ≠ 0 := fun h0 ↦ hz_ne (hker_IA z h0)
      have h2 := hIA_norm_sq z
      have h3 : 0 < ‖(ContinuousLinearMap.id ℝ E - A) z‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr h1)
      linarith
    have h2L_pos : 0 < 2 * ⟪L z, z⟫ := by
      have hb_eq : bseq k = (1 / (4 * N)) * ⟪L z, z⟫ := by
        change ⟪(ContinuousLinearMap.id ℝ E - A) z, z⟫ = _
        rw [hIA_apply, inner_smul_left, conj_trivial]
      have hLz_pos : 0 < ⟪L z, z⟫ := by
        have : 0 < (1 / (4 * N)) * ⟪L z, z⟫ := by linarith
        exact (mul_pos_iff_of_pos_left (by positivity)).mp this
      linarith
    let v : E := (Real.sqrt (2 * ⟪L z, z⟫))⁻¹ • z
    refine ⟨v, ?_, ?_⟩
    · rw [← hL_inner v]
      dsimp [v]
      rw [map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      have hsq : (Real.sqrt (2 * ⟪L z, z⟫))⁻¹ * ((Real.sqrt (2 * ⟪L z, z⟫))⁻¹ * ⟪L z, z⟫) =
          (2 * ⟪L z, z⟫)⁻¹ * ⟪L z, z⟫ := by
        rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt h2L_pos.le]
      rw [hsq]
      have hLz_ne : ⟪L z, z⟫ ≠ 0 := by linarith
      field_simp
    · dsimp [v]
      rw [map_smul, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, inv_pow,
        Real.sq_sqrt h2L_pos.le]
      have hIA_z : ‖(ContinuousLinearMap.id ℝ E - A) z‖ ^ 2 < δ * bseq k :=
        (hb_step k).trans_lt hk
      have hIA_eq : ‖(ContinuousLinearMap.id ℝ E - A) z‖ ^ 2 = (1 / (4 * N)) ^ 2 * ‖L z‖ ^ 2 := by
        rw [hIA_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hb_eq : bseq k = (1 / (4 * N)) * ⟪L z, z⟫ := by
        change ⟪(ContinuousLinearMap.id ℝ E - A) z, z⟫ = _
        rw [hIA_apply, inner_smul_left, conj_trivial]
      rw [hIA_eq, hb_eq] at hIA_z
      have hLz_bound : ‖L z‖ ^ 2 < 4 * N * δ * ⟪L z, z⟫ := by
        have hpos4 : 0 < 4 * N := by positivity
        have hmul := mul_lt_mul_of_pos_left hIA_z (sq_pos_of_pos hpos4)
        have hL1 : (4 * N) ^ 2 * ((1 / (4 * N)) ^ 2 * ‖L z‖ ^ 2) = ‖L z‖ ^ 2 := by field_simp
        have hR1 : (4 * N) ^ 2 * (δ * (1 / (4 * N) * ⟪L z, z⟫)) = 4 * N * δ * ⟪L z, z⟫ := by
          field_simp
        linarith
      have hLz_ne : ⟪L z, z⟫ ≠ 0 := by linarith
      calc (2 * ⟪L z, z⟫)⁻¹ * ‖L z‖ ^ 2
          < (2 * ⟪L z, z⟫)⁻¹ * (4 * N * δ * ⟪L z, z⟫) :=
            mul_lt_mul_of_pos_left hLz_bound (inv_pos.mpr h2L_pos)
        _ = 2 * N * δ := by field_simp; ring
        _ = 1 / ((n : ℝ) + 1) := by dsimp [δ]; field_simp
  choose vn hvn_sum hvn_L using hseq
  refine ⟨vn, hvn_sum, fun n ↦ ?_⟩
  simpa only [hL_apply] using hvn_L n

/-- Step 2: take a Hilbert ultraproduct along a nonprincipal ultrafilter on `ℕ` to obtain a
complete real Hilbert space `ℋ : Type u`, orthogonal representation `σ`, and reduced nonvanishing
$1$-cocycle `b`. -/
private lemma exists_cocycle_of_almost_harmonic_seq {G : Type u} {α : Type*}
    [Group G] [Fintype α] (gen : α → G) (inv : α ≃ α)
    (hinv : ∀ a : α, gen (inv a) = (gen a)⁻¹)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (reg : G →* (E ≃ₗᵢ[ℝ] E)) (vn : ℕ → E)
    (hvn_sum : ∀ n : ℕ, ∑ a : α, ‖reg (gen a) (vn n) - vn n‖ ^ 2 = 1)
    (hvn_L : ∀ n : ℕ, ‖∑ a : α, (vn n - reg (gen a) (vn n))‖ ^ 2 < 1 / ((n : ℝ) + 1)) :
    ∃ (ℋ : Type u) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℝ ℋ) (_ : CompleteSpace ℋ)
      (σ : G →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (b : G → ℋ),
      IsLinearIsometricCocycle σ b ∧
      (∀ w : ℋ, 1 ≤ ∑ a : α, ‖b (gen a) - (σ (gen a) w - w)‖ ^ 2) := by
  let L : E →L[ℝ] E :=
    ∑ a : α, (ContinuousLinearMap.id ℝ E -
      (reg (gen a)).toContinuousLinearEquiv.toContinuousLinearMap)
  have hL_apply : ∀ v : E, L v = ∑ a : α, (v - reg (gen a) v) := fun v ↦ by
    dsimp [L]
    rw [sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hL_sa : ∀ x y : E, ⟪L x, y⟫ = ⟪x, L y⟫ := fun x y ↦ by
    rw [hL_apply, hL_apply, sum_inner, inner_sum]
    have h1 : ∑ a : α, ⟪x - reg (gen a) x, y⟫ =
        ∑ a : α, ⟪x, y - reg (gen (inv a)) y⟫ :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [inner_sub_left, inner_sub_right, hinv a,
          Group.BurgerMozes.orth_inner_symm reg (gen a) x y]
    rw [h1]
    exact Fintype.sum_equiv inv (fun a ↦ ⟪x, y - reg (gen (inv a)) y⟫)
      (fun a ↦ ⟪x, y - reg (gen a) y⟫) fun _ ↦ rfl
  have hL_inner : ∀ v : E, 2 * ⟪L v, v⟫ = ∑ a : α, ‖reg (gen a) v - v‖ ^ 2 := fun v ↦ by
    rw [hL_apply, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [norm_sub_sq_real, (reg (gen a)).norm_map, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm v (reg (gen a) v)]
    ring
  have hbn_bdd : ∀ g : G, ∃ C : ℝ, ∀ n : ℕ, ‖reg g (vn n) - vn n‖ ≤ C := fun g ↦ by
    have hg : g ∈ Subgroup.closure (Set.range gen) := by rw [hgen]; trivial
    refine Subgroup.closure_induction
      (fun y hy ↦ ⟨1, fun n ↦ ?_⟩)
      ⟨0, fun n ↦ by simp⟩
      (fun x y _ _ ⟨Cx, hCx⟩ ⟨Cy, hCy⟩ ↦ ⟨Cx + Cy, fun n ↦ ?_⟩)
      (fun x _ ⟨Cx, hCx⟩ ↦ ⟨Cx, fun n ↦ ?_⟩) hg
    · rcases hy with ⟨a, rfl⟩
      have hle : ‖reg (gen a) (vn n) - vn n‖ ^ 2 ≤ 1 := by
        rw [← hvn_sum n]
        exact Finset.single_le_sum (f := fun b ↦ ‖reg (gen b) (vn n) - vn n‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)
      nlinarith [norm_nonneg (reg (gen a) (vn n) - vn n)]
    · have h1 : reg (x * y) (vn n) - vn n =
          (reg x (vn n) - vn n) + reg x (reg y (vn n) - vn n) := by
        rw [map_mul, linearIsometryEquiv_mul_apply, map_sub]; abel
      rw [h1]
      calc ‖(reg x (vn n) - vn n) + reg x (reg y (vn n) - vn n)‖
          ≤ ‖reg x (vn n) - vn n‖ + ‖reg x (reg y (vn n) - vn n)‖ := norm_add_le _ _
        _ = ‖reg x (vn n) - vn n‖ + ‖reg y (vn n) - vn n‖ := by rw [(reg x).norm_map]
        _ ≤ Cx + Cy := add_le_add (hCx n) (hCy n)
    · have h1 : ‖reg x⁻¹ (vn n) - vn n‖ = ‖reg x (vn n) - vn n‖ := by
        rw [← (reg x).norm_map, map_sub, ← linearIsometryEquiv_mul_apply, ← map_mul,
          mul_inv_cancel, map_one, linearIsometryEquiv_one_apply, norm_sub_rev]
      rw [h1]; exact hCx n
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of cofinite
  have h𝒰_le : (𝒰 : Filter ℕ) ≤ cofinite := Ultrafilter.of_le cofinite
  have hinner_bdd : ∀ x y : UltraSeq E, ∃ C : ℝ, ∀ n, |⟪x.seq n, y.seq n⟫| ≤ C := fun x y ↦ by
    obtain ⟨Cx, hCx⟩ := x.bdd; obtain ⟨Cy, hCy⟩ := y.bdd
    refine ⟨max Cx 0 * max Cy 0, fun n ↦ (abs_real_inner_le_norm _ _).trans ?_⟩
    exact mul_le_mul ((hCx n).trans (le_max_left _ _)) ((hCy n).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  let core : PreInnerProductSpace.Core ℝ (UltraSeq E) :=
    { inner := fun x y ↦ limUnder 𝒰 (fun n ↦ ⟪x.seq n, y.seq n⟫)
      conj_inner_symm := fun x y ↦ by
        simp only [conj_trivial]
        exact congrArg (limUnder 𝒰) (funext fun n ↦ real_inner_comm (x.seq n) (y.seq n))
      re_inner_nonneg := fun x ↦ by
        obtain ⟨C, hC⟩ := hinner_bdd x x
        exact ultraSeq_limUnder_nonneg hC (fun _ ↦ real_inner_self_nonneg) 𝒰
      add_left := fun x y z ↦ by
        obtain ⟨Cx, hCx⟩ := hinner_bdd x z; obtain ⟨Cy, hCy⟩ := hinner_bdd y z
        have heq : (fun n ↦ ⟪(x + y).seq n, z.seq n⟫) =
            fun n ↦ ⟪x.seq n, z.seq n⟫ + ⟪y.seq n, z.seq n⟫ :=
          funext fun n ↦ inner_add_left (x.seq n) (y.seq n) (z.seq n)
        rw [heq]
        exact ultraSeq_limUnder_add hCx hCy 𝒰
      smul_left := fun x y r ↦ by
        obtain ⟨C, hC⟩ := hinner_bdd x y
        simp only [conj_trivial]
        have heq : (fun n ↦ ⟪(r • x).seq n, y.seq n⟫) =
            fun n ↦ r * ⟪x.seq n, y.seq n⟫ :=
          funext fun n ↦ by
            change ⟪r • x.seq n, y.seq n⟫ = _
            rw [inner_smul_left, conj_trivial]
        rw [heq]
        exact ultraSeq_limUnder_mul_const r hC 𝒰 }
  let _ : PreInnerProductSpace.Core ℝ (UltraSeq E) := core
  let _ : SeminormedAddCommGroup (UltraSeq E) :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (c := core)
  let _ : InnerProductSpace ℝ (UltraSeq E) := InnerProductSpace.ofCore core
  let ℋ : Type u := UniformSpace.Completion (UltraSeq E)
  let σpreFun : G → UltraSeq E → UltraSeq E := fun g x ↦
    ⟨fun n ↦ reg g (x.seq n), by
      obtain ⟨C, hC⟩ := x.bdd
      exact ⟨C, fun n ↦ by rw [(reg g).norm_map]; exact hC n⟩⟩
  have hσpreFun_norm : ∀ (g : G) (x : UltraSeq E), ‖σpreFun g x‖ = ‖x‖ := fun g x ↦ by
    have hsq : ‖σpreFun g x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact congrArg (limUnder 𝒰) (funext fun n ↦ (reg g).inner_map_map (x.seq n) (x.seq n))
    nlinarith [norm_nonneg (σpreFun g x), norm_nonneg x]
  let σpre : G → (UltraSeq E →L[ℝ] UltraSeq E) := fun g ↦
    LinearMap.mkContinuous
      { toFun := σpreFun g
        map_add' := fun x y ↦ UltraSeq.ext (funext fun n ↦ map_add (reg g) (x.seq n) (y.seq n))
        map_smul' := fun r x ↦ UltraSeq.ext (funext fun n ↦ map_smul (reg g) r (x.seq n)) }
      1
      (fun x ↦ by rw [one_mul]; exact (hσpreFun_norm g x).le)
  let σ : G →* (ℋ ≃ₗᵢ[ℝ] ℋ) :=
    { toFun := fun g ↦
        { toLinearMap := (σpre g).completion.toLinearMap
          invFun := (σpre g⁻¹).completion
          left_inv := fun w ↦ UniformSpace.Completion.induction_on w
            (isClosed_eq ((σpre g⁻¹).completion.continuous.comp (σpre g).completion.continuous)
              continuous_id)
            (fun x ↦ by
              change (σpre g⁻¹).completion ((σpre g).completion (x : ℋ)) = (x : ℋ)
              rw [ContinuousLinearMap.completion_apply_coe,
                ContinuousLinearMap.completion_apply_coe]
              congr 1
              refine UltraSeq.ext (funext fun n ↦ ?_)
              change reg g⁻¹ (reg g (x.seq n)) = x.seq n
              rw [← linearIsometryEquiv_mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl)
          right_inv := fun w ↦ UniformSpace.Completion.induction_on w
            (isClosed_eq ((σpre g).completion.continuous.comp (σpre g⁻¹).completion.continuous)
              continuous_id)
            (fun x ↦ by
              change (σpre g).completion ((σpre g⁻¹).completion (x : ℋ)) = (x : ℋ)
              rw [ContinuousLinearMap.completion_apply_coe,
                ContinuousLinearMap.completion_apply_coe]
              congr 1
              refine UltraSeq.ext (funext fun n ↦ ?_)
              change reg g (reg g⁻¹ (x.seq n)) = x.seq n
              rw [← linearIsometryEquiv_mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl)
          norm_map' := fun w ↦ UniformSpace.Completion.induction_on w
            (isClosed_eq (σpre g).completion.continuous.norm continuous_norm)
            (fun x ↦ by
              change ‖(σpre g).completion (x : ℋ)‖ = ‖(x : ℋ)‖
              rw [ContinuousLinearMap.completion_apply_coe, UniformSpace.Completion.norm_coe,
                UniformSpace.Completion.norm_coe]
              change ‖σpreFun g x‖ = ‖x‖
              rw [hσpreFun_norm]) }
      map_one' := by
        ext w
        refine UniformSpace.Completion.induction_on w
          (isClosed_eq (σpre 1).completion.continuous continuous_id)
          (fun x ↦ ?_)
        change (σpre 1).completion (x : ℋ) = (x : ℋ)
        rw [ContinuousLinearMap.completion_apply_coe]
        congr 1
        refine UltraSeq.ext (funext fun n ↦ ?_)
        change reg 1 (x.seq n) = x.seq n
        simp
      map_mul' := fun g h ↦ by
        ext w
        refine UniformSpace.Completion.induction_on w
          (isClosed_eq (σpre (g * h)).completion.continuous
            ((σpre g).completion.continuous.comp (σpre h).completion.continuous))
          (fun x ↦ ?_)
        change (σpre (g * h)).completion (x : ℋ) =
          (σpre g).completion ((σpre h).completion (x : ℋ))
        rw [ContinuousLinearMap.completion_apply_coe, ContinuousLinearMap.completion_apply_coe,
          ContinuousLinearMap.completion_apply_coe]
        congr 1
        refine UltraSeq.ext (funext fun n ↦ ?_)
        change reg (g * h) (x.seq n) = reg g (reg h (x.seq n))
        rw [map_mul]; rfl }
  let bpre : G → UltraSeq E := fun g ↦ ⟨fun n ↦ reg g (vn n) - vn n, hbn_bdd g⟩
  let b : G → ℋ := fun g ↦ (bpre g : ℋ)
  have hb_cocycle : IsLinearIsometricCocycle σ b := isLinearIsometricCocycle_iff.mpr fun g h ↦ by
    dsimp [b]
    change (bpre (g * h) : ℋ) = σ g (bpre h : ℋ) + (bpre g : ℋ)
    change (bpre (g * h) : ℋ) = (σpre g).completion (bpre h : ℋ) + (bpre g : ℋ)
    rw [ContinuousLinearMap.completion_apply_coe, ← UniformSpace.Completion.coe_add]
    congr 1
    refine UltraSeq.ext (funext fun n ↦ ?_)
    change reg (g * h) (vn n) - vn n =
      reg g (reg h (vn n) - vn n) + (reg g (vn n) - vn n)
    rw [map_mul, linearIsometryEquiv_mul_apply, map_sub]; abel
  have hlower_coe : ∀ u : UltraSeq E,
      1 ≤ ∑ a : α, ‖b (gen a) - (σ (gen a) (u : ℋ) - (u : ℋ))‖ ^ 2 := by
    intro u
    obtain ⟨Cu, hCu⟩ := u.bdd
    have hterm_eq : ∀ a : α, ‖b (gen a) - (σ (gen a) (u : ℋ) - (u : ℋ))‖ ^ 2 =
        limUnder 𝒰
          (fun n ↦ ‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖ ^ 2) :=
      fun a ↦ by
        change ‖(bpre (gen a) : ℋ) - ((σpre (gen a)).completion (u : ℋ) - (u : ℋ))‖ ^ 2 = _
        rw [ContinuousLinearMap.completion_apply_coe, ← UniformSpace.Completion.coe_sub,
          ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe,
          ← real_inner_self_eq_norm_sq]
        exact congrArg (limUnder (𝒰 : Filter ℕ))
          (funext fun n ↦ real_inner_self_eq_norm_sq _)
    simp_rw [hterm_eq]
    have hbdd_a : ∀ a : α, ∃ C : ℝ, ∀ n,
        |‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖ ^ 2| ≤ C :=
      fun a ↦ by
        obtain ⟨Cb, hCb⟩ := hbn_bdd (gen a)
        refine ⟨(max Cb 0 + 2 * max Cu 0) ^ 2, fun n ↦ ?_⟩
        rw [abs_of_nonneg (sq_nonneg _)]
        have h1 : ‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖ ≤
            max Cb 0 + 2 * max Cu 0 := by
          calc ‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖
              ≤ ‖reg (gen a) (vn n) - vn n‖ + ‖reg (gen a) (u.seq n) - u.seq n‖ :=
                norm_sub_le _ _
            _ ≤ ‖reg (gen a) (vn n) - vn n‖ + (‖reg (gen a) (u.seq n)‖ + ‖u.seq n‖) :=
                add_le_add le_rfl (norm_sub_le _ _)
            _ = ‖reg (gen a) (vn n) - vn n‖ + 2 * ‖u.seq n‖ := by
                rw [(reg (gen a)).norm_map]; ring
            _ ≤ max Cb 0 + 2 * max Cu 0 := by
                have := (hCb n).trans (le_max_left Cb 0)
                have := (hCu n).trans (le_max_left Cu 0)
                linarith
        nlinarith [norm_nonneg ((reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n))]
    have hsum_lim :
        Tendsto (fun n ↦
          ∑ a : α, ‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖ ^ 2) 𝒰
          (𝓝 (∑ a : α, limUnder 𝒰
            (fun n ↦ ‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖ ^ 2))) := by
      classical
      suffices ∀ T : Finset α,
          Tendsto (fun n ↦ ∑ a ∈ T,
            ‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖ ^ 2) 𝒰
            (𝓝 (∑ a ∈ T, limUnder 𝒰
              (fun n ↦ ‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖ ^ 2)))
        from this Finset.univ
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        simp only [Finset.sum_insert ha]
        exact (ultraSeq_tendsto_limUnder (hbdd_a a).choose_spec 𝒰).add ih
    have hlow_n : ∀ n : ℕ, 1 - 4 * ‖L (vn n)‖ * max Cu 0 ≤
        ∑ a : α, ‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖ ^ 2 :=
      fun n ↦ by
        have hrewrite :
            ∑ a : α, ‖(reg (gen a) (vn n) - vn n) - (reg (gen a) (u.seq n) - u.seq n)‖ ^ 2 =
              2 * ⟪L (vn n - u.seq n), vn n - u.seq n⟫ := by
          rw [hL_inner (vn n - u.seq n)]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_sub]; congr 1; abel_nf
        rw [hrewrite, map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hL_sa (u.seq n),
          real_inner_comm (L (vn n)) (u.seq n)]
        have h1 : 2 * ⟪L (vn n), vn n⟫ = 1 := by rw [hL_inner (vn n), hvn_sum n]
        have h2 : 0 ≤ 2 * ⟪L (u.seq n), u.seq n⟫ := by
          rw [hL_inner (u.seq n)]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        have h3 : ⟪L (vn n), u.seq n⟫ ≤ ‖L (vn n)‖ * max Cu 0 := by
          calc ⟪L (vn n), u.seq n⟫ ≤ ‖L (vn n)‖ * ‖u.seq n‖ := real_inner_le_norm _ _
            _ ≤ ‖L (vn n)‖ * max Cu 0 :=
                mul_le_mul_of_nonneg_left ((hCu n).trans (le_max_left _ _)) (norm_nonneg _)
        linarith
    have hL_zero : Tendsto (fun n : ℕ ↦ 1 - 4 * ‖L (vn n)‖ * max Cu 0) 𝒰 (𝓝 1) := by
      have ht_atTop : Tendsto (fun n : ℕ ↦ ‖L (vn n)‖) atTop (𝓝 0) := by
        have hsq : Tendsto (fun n : ℕ ↦ ‖L (vn n)‖ ^ 2) atTop (𝓝 0) :=
          squeeze_zero (fun _ ↦ sq_nonneg _)
            (fun n ↦ (show ‖L (vn n)‖ ^ 2 < 1 / ((n : ℝ) + 1) by
              simpa only [hL_apply] using hvn_L n).le)
            tendsto_one_div_add_atTop_nhds_zero_nat
        have hrt := (Real.continuous_sqrt.tendsto 0).comp hsq
        simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hrt
      have ht_cof : Tendsto (fun n : ℕ ↦ ‖L (vn n)‖) cofinite (𝓝 0) := by
        rwa [Nat.cofinite_eq_atTop]
      have ht_𝒰 : Tendsto (fun n : ℕ ↦ ‖L (vn n)‖) 𝒰 (𝓝 0) := ht_cof.mono_left h𝒰_le
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (((tendsto_const_nhds (x := (4 : ℝ))).mul ht_𝒰).mul (tendsto_const_nhds (x := max Cu 0)))
      simpa using h1
    exact le_of_tendsto_of_tendsto hL_zero hsum_lim (Eventually.of_forall hlow_n)
  refine ⟨ℋ, inferInstance, inferInstance, inferInstance, σ, b, hb_cocycle, fun w ↦ ?_⟩
  refine UniformSpace.Completion.induction_on w ?_ hlower_coe
  have hsum_cont : Continuous (fun w : ℋ ↦ ∑ a : α, ‖b (gen a) - (σ (gen a) w - w)‖ ^ 2) := by
    classical
    suffices ∀ T : Finset α, Continuous (fun w : ℋ ↦ ∑ a ∈ T, ‖b (gen a) - (σ (gen a) w - w)‖ ^ 2)
      from this Finset.univ
    intro T
    induction T using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((continuous_const.sub ((σ (gen a)).continuous.sub continuous_id)).norm.pow 2).add ih
  exact isClosed_le continuous_const hsum_cont

/-- Step 3: orthogonally project a nonvanishing reduced $1$-cocycle onto the orthogonal complement
of the closed coboundaries in `PiLp 2 (fun _ : α ↦ ℋ)` to produce a nonzero harmonic $1$-cocycle.
-/
private lemma exists_nonzero_harmonicCocycle_of_reduced_lb {G : Type u} {α : Type*}
    [Group G] [Fintype α] (gen : α → G) (inv : α ≃ α)
    (hinv : ∀ a : α, gen (inv a) = (gen a)⁻¹)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℝ ℋ] [CompleteSpace ℋ]
    (σ : G →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (b : G → ℋ)
    (hb_coc : IsLinearIsometricCocycle σ b)
    (hb_lb : ∀ w : ℋ, 1 ≤ ∑ a : α, ‖b (gen a) - (σ (gen a) w - w)‖ ^ 2) :
    ∃ c₀ : G → ℋ, IsLinearIsometricCocycle σ c₀ ∧ IsHarmonicCocycle gen c₀ ∧ c₀ ≠ 0 := by
  let V := PiLp 2 (fun _ : α ↦ ℋ)
  have hΦ_ex : ∀ g : G, ∃ Φ : V →L[ℝ] ℋ, ∀ (c : G → ℋ) (f : V),
      IsLinearIsometricCocycle σ c → (∀ a : α, f a = c (gen a)) → c g = Φ f := by
    intro g
    have hg : g ∈ Subgroup.closure (Set.range gen) := by rw [hgen]; trivial
    refine Subgroup.closure_induction ?_ ⟨0, fun c f hc _ ↦ by simp [hc.map_one]⟩ ?_ ?_ hg
    · rintro _ ⟨a, rfl⟩
      exact ⟨PiLp.proj 2 (fun _ : α ↦ ℋ) a, fun c f _ hf ↦ (hf a).symm⟩
    · rintro x y _ _ ⟨Φx, hΦx⟩ ⟨Φy, hΦy⟩
      refine ⟨((σ x).toContinuousLinearEquiv.toContinuousLinearMap.comp Φy) + Φx,
        fun c f hc hf ↦ ?_⟩
      rw [isLinearIsometricCocycle_iff.mp hc x y, hΦy c f hc hf, hΦx c f hc hf]
      rfl
    · rintro x _ ⟨Φx, hΦx⟩
      refine ⟨-((σ x⁻¹).toContinuousLinearEquiv.toContinuousLinearMap.comp Φx),
        fun c f hc hf ↦ ?_⟩
      have h1 := hc.apply_inv_mul x 1
      rw [mul_one, hc.map_one, zero_sub, map_neg, hΦx c f hc hf] at h1
      exact h1
  choose Φ hΦ using hΦ_ex
  let Z_sub : Submodule ℝ V :=
    { carrier := {f : V | ∃ c : G → ℋ, IsLinearIsometricCocycle σ c ∧ ∀ a : α, f a = c (gen a)}
      zero_mem' := ⟨0, isLinearIsometricCocycle_iff.mpr fun _ _ ↦ by simp, fun _ ↦ rfl⟩
      add_mem' := by
        rintro f₁ f₂ ⟨c₁, hc₁, hf₁⟩ ⟨c₂, hc₂, hf₂⟩
        refine ⟨c₁ + c₂, isLinearIsometricCocycle_iff.mpr fun g h ↦ ?_, fun a ↦ ?_⟩
        · simp only [Pi.add_apply, isLinearIsometricCocycle_iff.mp hc₁ g h,
            isLinearIsometricCocycle_iff.mp hc₂ g h, map_add]
          abel
        · rw [PiLp.add_apply, hf₁ a, hf₂ a]; rfl
      smul_mem' := by
        rintro r f ⟨c, hc, hf⟩
        refine ⟨r • c, isLinearIsometricCocycle_iff.mpr fun g h ↦ ?_, fun a ↦ ?_⟩
        · simp only [Pi.smul_apply, isLinearIsometricCocycle_iff.mp hc g h, map_smul, smul_add]
        · rw [PiLp.smul_apply, hf a]; rfl }
  have hZ_eq : (Z_sub : Set V) =
      (⋂ g : G, ⋂ h : G, {f : V | Φ (g * h) f = σ g (Φ h f) + Φ g f}) ∩
        (⋂ a : α, {f : V | f a = Φ (gen a) f}) := by
    ext f
    simp only [SetLike.mem_coe, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨c, hc, hf⟩
      refine ⟨fun g h ↦ ?_, fun a ↦ ?_⟩
      · rw [← hΦ (g * h) c f hc hf, ← hΦ h c f hc hf, ← hΦ g c f hc hf]
        exact isLinearIsometricCocycle_iff.mp hc g h
      · rw [hf a, ← hΦ (gen a) c f hc hf]
    · rintro ⟨hcoc, hcoord⟩
      refine ⟨fun g ↦ Φ g f, isLinearIsometricCocycle_iff.mpr hcoc, hcoord⟩
  have hZ_closed : IsClosed (Z_sub : Set V) := by
    rw [hZ_eq]
    refine IsClosed.inter
      (isClosed_iInter fun g ↦ isClosed_iInter fun h ↦ isClosed_eq (Φ (g * h)).continuous
        (((σ g).continuous.comp (Φ h).continuous).add (Φ g).continuous))
      (isClosed_iInter fun a ↦ isClosed_eq (PiLp.continuous_apply 2 _ a) (Φ (gen a)).continuous)
  let δ : ℋ →ₗ[ℝ] V :=
    { toFun := fun w ↦ WithLp.toLp 2 (fun a : α ↦ σ (gen a) w - w)
      map_add' := fun w₁ w₂ ↦ by
        ext a
        change σ (gen a) (w₁ + w₂) - (w₁ + w₂) =
          (σ (gen a) w₁ - w₁) + (σ (gen a) w₂ - w₂)
        rw [map_add]; abel
      map_smul' := fun r w ↦ by
        ext a
        change σ (gen a) (r • w) - r • w = r • (σ (gen a) w - w)
        rw [map_smul, smul_sub] }
  let B_cl : Submodule ℝ V := (LinearMap.range δ).topologicalClosure
  have _ : CompleteSpace B_cl := (LinearMap.range δ).isClosed_topologicalClosure.completeSpace_coe
  have hB_le_Z : B_cl ≤ Z_sub := by
    refine Submodule.topologicalClosure_minimal _ ?_ hZ_closed
    rintro _ ⟨w, rfl⟩
    refine ⟨fun g ↦ σ g w - w, isLinearIsometricCocycle_iff.mpr fun g h ↦ ?_, fun _ ↦ rfl⟩
    have hmul : σ (g * h) w = σ g (σ h w) := by rw [map_mul]; rfl
    rw [hmul, map_sub]; abel
  let b_vec : V := WithLp.toLp 2 (fun a : α ↦ b (gen a))
  have hb_mem : b_vec ∈ Z_sub := ⟨b, hb_coc, fun _ ↦ rfl⟩
  let f₀ : V := b_vec - B_cl.starProjection b_vec
  have hf₀_mem : f₀ ∈ Z_sub :=
    Z_sub.sub_mem hb_mem (hB_le_Z (B_cl.starProjection_apply_mem b_vec))
  obtain ⟨c₀, hc₀, hf₀_eq⟩ := hf₀_mem
  have hc₀_ne : c₀ ≠ 0 := by
    intro hzero
    have hf₀_zero : f₀ = 0 := by ext a; rw [hf₀_eq a, hzero]; rfl
    have hb_in_B : b_vec ∈ B_cl := by
      have heq : b_vec = B_cl.starProjection b_vec := sub_eq_zero.mp hf₀_zero
      rw [heq]; exact B_cl.starProjection_apply_mem b_vec
    have hb_cl : b_vec ∈ closure (LinearMap.range δ : Set V) := by
      rw [← Submodule.topologicalClosure_coe]
      exact hb_in_B
    obtain ⟨u, ⟨w, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hb_cl 1 one_pos
    rw [dist_eq_norm] at hdist
    have hsq_lt : ‖b_vec - δ w‖ ^ 2 < 1 := by
      have hnn : 0 ≤ ‖b_vec - δ w‖ := norm_nonneg _
      nlinarith
    have hsq_eq : ‖b_vec - δ w‖ ^ 2 = ∑ a : α, ‖b (gen a) - (σ (gen a) w - w)‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [real_inner_self_eq_norm_sq]; rfl
    linarith [hb_lb w]
  have hf₀_orth : f₀ ∈ B_clᗮ := B_cl.sub_starProjection_mem_orthogonal b_vec
  have hc₀_inv : ∀ a : α, σ (gen a)⁻¹ (c₀ (gen a)) = -c₀ (gen (inv a)) := fun a ↦ by
    have h0 := isLinearIsometricCocycle_iff.mp hc₀ (gen a)⁻¹ (gen a)
    rw [inv_mul_cancel, hc₀.map_one] at h0
    have h1 : σ (gen a)⁻¹ (c₀ (gen a)) = -c₀ (gen a)⁻¹ :=
      eq_neg_of_add_eq_zero_left h0.symm
    rw [h1, ← hinv a]
  have hinner_zero : ∀ w : ℋ, ⟪∑ a : α, c₀ (gen a), w⟫ = 0 := fun w ↦ by
    have hmem : δ w ∈ B_cl := Submodule.le_topologicalClosure _ ⟨w, rfl⟩
    have horth : ⟪δ w, f₀⟫ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal' B_cl f₀).mp hf₀_orth (δ w) hmem
    rw [PiLp.inner_apply] at horth
    have hterm : ∑ a : α, ⟪(δ w) a, f₀ a⟫ =
        ∑ a : α, (⟪w, -c₀ (gen (inv a))⟫ - ⟪w, c₀ (gen a)⟫) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      change ⟪σ (gen a) w - w, f₀ a⟫ = _
      rw [hf₀_eq a, inner_sub_left, Group.BurgerMozes.orth_inner_symm σ (gen a) w (c₀ (gen a)),
        hc₀_inv a]
    rw [hterm, Finset.sum_sub_distrib] at horth
    have hneg_sum : ∑ a : α, ⟪w, -c₀ (gen (inv a))⟫ = -∑ a : α, ⟪w, c₀ (gen a)⟫ := by
      simp_rw [inner_neg_right, Finset.sum_neg_distrib]
      congr 1
      exact Fintype.sum_equiv inv (fun a ↦ ⟪w, c₀ (gen (inv a))⟫)
        (fun a ↦ ⟪w, c₀ (gen a)⟫) fun _ ↦ rfl
    rw [hneg_sum, ← inner_sum, real_inner_comm] at horth
    linarith
  have hc₀_harm : IsHarmonicCocycle gen c₀ := isHarmonicCocycle_iff.mpr <|
    inner_self_eq_zero.mp (hinner_zero (∑ a : α, c₀ (gen a)))
  exact ⟨c₀, hc₀, hc₀_harm, hc₀_ne⟩

/-- **Shalom's Harmonic Cocycle Criterion**: if `G : Type u` is generated by a symmetric finite
family `gen : α → G` (`gen (inv a) = (gen a)⁻¹`) and every harmonic linear-isometric $1$-cocycle
with values in a complete real Hilbert space in `Type u` vanishes identically, then `G` has
Kazhdan's Property $(\mathrm{T})$. -/
theorem hasPropertyT_of_forall_isHarmonicCocycle_eq_zero {G : Type u} {α : Type*}
    [Group G] [Fintype α] (gen : α → G) (inv : α ≃ α)
    (hinv : ∀ a : α, gen (inv a) = (gen a)⁻¹)
    (hgen : Subgroup.closure (Set.range gen) = ⊤)
    (hharm : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (π : G →* (H ≃ₗᵢ[ℝ] H)) (c : G → H),
      IsLinearIsometricCocycle π c → IsHarmonicCocycle gen c → c = 0) :
    HasPropertyT G := by
  classical
  rcases isEmpty_or_nonempty α with hEmpty | hNonempty
  · have hbot : (⊤ : Subgroup G) = ⊥ := by
      rw [← hgen, Set.range_eq_empty, Subgroup.closure_empty]
    have : Subsingleton G := ⟨fun x y ↦ by
      have hx : x ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top y
      simp only [Subgroup.mem_bot] at hx hy
      rw [hx, hy]⟩
    exact hasPropertyT_of_finite G
  · by_contra hnotT
    have hnotKP : ∀ n : ℕ, ¬ (⊤ : Subgroup G).IsKazhdanPair.{u}
        (Finset.univ.image gen) (1 / ((n : ℝ) + 1)) := fun n hKP ↦
      hnotT (hasPropertyT_iff_exists_isKazhdanPair.mpr
        ⟨Finset.univ.image gen, 1 / ((n : ℝ) + 1), by positivity, hKP⟩)
    simp only [Subgroup.isKazhdanPair_def, not_forall, not_exists, not_and] at hnotKP
    choose H₀ hH₀_norm hH₀_inner hH₀_comp ρ₀ hρ₀_unit hξ₀ hinv₀ using hnotKP
    let E_ℂ : Type u := lp H₀ 2
    let ρ_sum : ContRepresentation ℂ G E_ℂ := ContRepresentation.hilbertSum ρ₀ hρ₀_unit
    have hρ_sum_unit : ρ_sum.IsUnitary := ContRepresentation.isUnitary_hilbertSum ρ₀ hρ₀_unit
    let _ : InnerProductSpace ℝ E_ℂ := InnerProductSpace.complexToReal
    let reg : G →* (E_ℂ ≃ₗᵢ[ℝ] E_ℂ) :=
      { toFun := fun g ↦
          { toFun := ρ_sum g
            invFun := ρ_sum g⁻¹
            left_inv := fun v ↦ by
              change (ρ_sum g⁻¹ * ρ_sum g) v = v
              rw [← map_mul, inv_mul_cancel, map_one]; rfl
            right_inv := fun v ↦ by
              change (ρ_sum g * ρ_sum g⁻¹) v = v
              rw [← map_mul, mul_inv_cancel, map_one]; rfl
            map_add' := fun u v ↦ (ρ_sum g).map_add u v
            map_smul' := fun r v ↦ by
              change ρ_sum g ((r : ℂ) • v) = (r : ℂ) • ρ_sum g v
              exact (ρ_sum g).map_smul (r : ℂ) v
            norm_map' := fun v ↦ hρ_sum_unit.norm_map g v }
        map_one' := by ext v i; change ρ_sum 1 v i = v i; rw [map_one]; rfl
        map_mul' := fun g h ↦ by
          ext v i; change ρ_sum (g * h) v i = ρ_sum g (ρ_sum h v) i
          rw [map_mul]; rfl }
    have hreg_inv : ∀ v : E_ℂ, (∀ g : G, reg g v = v) → v = 0 := fun v hv ↦ by
      have hv_sum : v ∈ ρ_sum.invariants := fun g ↦ hv g
      rw [ContRepresentation.mem_invariants_hilbertSum_iff] at hv_sum
      ext n
      by_contra hne
      exact hinv₀ n (v n) hne fun g ↦ hv_sum n g.1
    have hξ : ∀ n : ℕ, ∃ ξ : E_ℂ, ‖ξ‖ = 1 ∧
        ∀ a : α, ‖reg (gen a) ξ - ξ‖ < 1 / ((n : ℝ) + 1) := fun n ↦ by
      obtain ⟨ξn, hξn_norm, hξn_move⟩ := hξ₀ n
      refine ⟨lp.single 2 n ξn, by rw [lp.norm_single (by norm_num), hξn_norm], fun a ↦ ?_⟩
      change ‖ρ_sum (gen a) (lp.single 2 n ξn) - lp.single 2 n ξn‖ < 1 / ((n : ℝ) + 1)
      rw [ContRepresentation.hilbertSum_apply_single, ← lp.single_sub, lp.norm_single (by norm_num)]
      exact hξn_move (gen a) (Finset.mem_image_of_mem gen (Finset.mem_univ a))
    obtain ⟨vn, hvn_sum, hvn_L⟩ :=
      exists_almost_harmonic_seq_of_rep gen inv hinv hgen reg hreg_inv hξ
    obtain ⟨ℋ, hℋ_norm, hℋ_inner, hℋ_comp, σ, b, hb_coc, hb_lb⟩ :=
      exists_cocycle_of_almost_harmonic_seq gen inv hinv hgen reg vn hvn_sum hvn_L
    obtain ⟨c₀, hc₀, hc₀_harm, hc₀_ne⟩ :=
      exists_nonzero_harmonicCocycle_of_reduced_lb gen inv hinv hgen σ b hb_coc hb_lb
    exact hc₀_ne (hharm ℋ σ c₀ hc₀ hc₀_harm)

end UltraproductConverse

/-! ### Characterizations of Property (T) and Property (FH), and Guichardet's Equivalence -/

section Characterizations

/-- **Shalom's Harmonic $1$-Cocycle Characterization of Property $(\mathrm{T})$**: a discrete
group `G : Type u` generated by a symmetric finite family `gen : α → G`
(`gen (inv a) = (gen a)⁻¹`) has Kazhdan's Property $(\mathrm{T})$ if and only if every harmonic
linear-isometric $1$-cocycle on `G` into a complete real Hilbert space in `Type u` vanishes
identically. -/
theorem hasPropertyT_iff_forall_isHarmonicCocycle_eq_zero {G : Type u} {α : Type*}
    [Group G] [Fintype α] (gen : α → G) (inv : α ≃ α)
    (hinv : ∀ a : α, gen (inv a) = (gen a)⁻¹)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    HasPropertyT G ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (π : G →* (H ≃ₗᵢ[ℝ] H)) (c : G → H),
        IsLinearIsometricCocycle π c → IsHarmonicCocycle gen c → c = 0 :=
  ⟨fun hT _ _ _ _ _ _ hc hh ↦ hT.eq_zero_of_isHarmonicCocycle hgen hc hh,
    hasPropertyT_of_forall_isHarmonicCocycle_eq_zero gen inv hinv hgen⟩

/-- **Shalom's Harmonic $1$-Cocycle Characterization of Property $(\mathrm{FH})$**: a discrete
group `G : Type u` generated by a symmetric finite family `gen : α → G`
(`gen (inv a) = (gen a)⁻¹`) has Serre's Property $(\mathrm{FH})$ if and only if every harmonic
linear-isometric $1$-cocycle on `G` into a complete real Hilbert space in `Type u` vanishes
identically. -/
theorem hasPropertyFH_iff_forall_isHarmonicCocycle_eq_zero {G : Type u} {α : Type*}
    [Group G] [Fintype α] (gen : α → G) (inv : α ≃ α)
    (hinv : ∀ a : α, gen (inv a) = (gen a)⁻¹)
    (hgen : Subgroup.closure (Set.range gen) = ⊤) :
    HasPropertyFH.{u} G ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (π : G →* (H ≃ₗᵢ[ℝ] H)) (c : G → H),
        IsLinearIsometricCocycle π c → IsHarmonicCocycle gen c → c = 0 :=
  ⟨fun hFH _ _ _ _ _ _ hc hh ↦ hFH.eq_zero_of_isHarmonicCocycle hgen hc hh,
    fun h ↦ (hasPropertyT_of_forall_isHarmonicCocycle_eq_zero gen inv hinv hgen h).hasPropertyFH⟩

/-- **Finset Harmonic $1$-Cocycle Characterization of Property $(\mathrm{T})$**: for a symmetric
finite generating set `S : Finset G` (`∀ s ∈ S, s⁻¹ ∈ S` and `Subgroup.closure S = ⊤`), `G` has
Kazhdan's Property $(\mathrm{T})$ if and only if every linear-isometric $1$-cocycle satisfying
`∑ s ∈ S, c s = 0` vanishes identically. -/
theorem hasPropertyT_iff_forall_isHarmonicCocycle_finset {G : Type u} [Group G] (S : Finset G)
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set G) = ⊤) :
    HasPropertyT G ↔
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (π : G →* (H ≃ₗᵢ[ℝ] H)) (c : G → H),
        IsLinearIsometricCocycle π c → ∑ s ∈ S, c s = 0 → c = 0 := by
  let inv : S ≃ S :=
    { toFun := fun s ↦ ⟨s.1⁻¹, hS_symm s.1 s.2⟩
      invFun := fun s ↦ ⟨s.1⁻¹, hS_symm s.1 s.2⟩
      left_inv := fun s ↦ Subtype.ext (inv_inv s.1)
      right_inv := fun s ↦ Subtype.ext (inv_inv s.1) }
  have hgen : Subgroup.closure (Set.range (Subtype.val : S → G)) = ⊤ := by
    rwa [Subtype.range_coe]
  rw [hasPropertyT_iff_forall_isHarmonicCocycle_eq_zero (Subtype.val : S → G) inv
    (fun _ ↦ rfl) hgen]
  refine forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun c ↦
      imp_congr_right fun _ ↦ imp_congr_left ?_
  rw [isHarmonicCocycle_iff, Finset.sum_coe_sort S c]

/-- **Guichardet's Rigidity Theorem (`(FH) ⟹ (T)`)**: every finitely generated discrete group
`G : Type u` with Serre's Property $(\mathrm{FH})$ has Kazhdan's Property $(\mathrm{T})$. -/
theorem HasPropertyFH.hasPropertyT {G : Type u} [Group G] [Group.FG G]
    (hG : HasPropertyFH.{u} G) : HasPropertyT G := by
  classical
  obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  let S : Finset G := hS₀_fin.toFinset ∪ hS₀_fin.toFinset.image (·⁻¹)
  have hS_symm : ∀ s ∈ S, s⁻¹ ∈ S := fun s hs ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset] at hs ⊢
    rcases hs with hs₀ | ⟨t, ht, rfl⟩
    · right; exact ⟨s, hs₀, rfl⟩
    · left; simpa using ht
  have hS_gen : Subgroup.closure (S : Set G) = ⊤ := by
    rw [eq_top_iff, ← hS₀_gen]
    exact Subgroup.closure_mono fun s hs ↦ by
      simp [S, hs]
  exact (hasPropertyT_iff_forall_isHarmonicCocycle_finset S hS_symm hS_gen).mpr
    fun H _ _ _ π c hc hsum ↦
      hG.eq_zero_of_isHarmonicCocycle (gen := (Subtype.val : S → G))
        (by rwa [Subtype.range_coe]) hc
        (isHarmonicCocycle_iff.mpr (by rw [Finset.sum_coe_sort S c]; exact hsum))

/-- **Delorme--Guichardet Rigidity Equivalence**: a finitely generated discrete group `G : Type u`
has Kazhdan's Property $(\mathrm{T})$ if and only if it has Serre's Property $(\mathrm{FH})$. -/
theorem hasPropertyT_iff_hasPropertyFH {G : Type u} [Group G] [Group.FG G] :
    HasPropertyT G ↔ HasPropertyFH.{u} G :=
  ⟨HasPropertyT.hasPropertyFH, HasPropertyFH.hasPropertyT⟩

end Characterizations

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity and negative sharpness witness: `Multiplicative ℤ` admits a symmetric finite
generating family `gen : Bool → Multiplicative ℤ` and a nonzero harmonic linear-isometric
$1$-cocycle into `ℝ` (with trivial representation). -/
theorem exists_nonzero_harmonicCocycle_multiplicative_int :
    ∃ (gen : Bool → Multiplicative ℤ) (inv : Bool ≃ Bool)
      (π : Multiplicative ℤ →* (ℝ ≃ₗᵢ[ℝ] ℝ)) (c : Multiplicative ℤ → ℝ),
      (∀ b, gen (inv b) = (gen b)⁻¹) ∧
      Subgroup.closure (Set.range gen) = ⊤ ∧
      IsLinearIsometricCocycle π c ∧
      IsHarmonicCocycle gen c ∧
      c ≠ 0 := by
  let gen : Bool → Multiplicative ℤ :=
    fun b ↦ if b then Multiplicative.ofAdd 1 else Multiplicative.ofAdd (-1)
  let inv : Bool ≃ Bool :=
    ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
  let c : Multiplicative ℤ → ℝ := fun g ↦ ((Multiplicative.toAdd g : ℤ) : ℝ)
  refine ⟨gen, inv, 1, c, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    cases b <;> rfl
  · rw [eq_top_iff]
    intro g _
    have h1 : Multiplicative.ofAdd (1 : ℤ) ∈ Set.range gen := ⟨true, rfl⟩
    have hg : (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g) = g := by
      rw [← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [← hg]
    exact (Subgroup.closure (Set.range gen)).zpow_mem (Subgroup.subset_closure h1)
      (Multiplicative.toAdd g)
  · intro g h
    simp only [MonoidHom.one_apply, LinearIsometryEquiv.coe_one, id_eq, c]
    rw [toAdd_mul, Int.cast_add, add_comm]
  · rw [isHarmonicCocycle_iff, Fintype.sum_bool]
    simp [gen, c]
  · intro h0
    have h1 : c (Multiplicative.ofAdd 1) = 0 := congrFun h0 (Multiplicative.ofAdd 1)
    simp [c] at h1

/-- Sharpness check: `exists_nonzero_harmonicCocycle_multiplicative_int` directly rules out
`HasPropertyT (Multiplicative ℤ)` via `Group.HasPropertyT.eq_zero_of_isHarmonicCocycle`. -/
theorem not_hasPropertyT_multiplicative_int_via_harmonicCocycle :
    ¬ HasPropertyT (Multiplicative ℤ) := by
  obtain ⟨gen, inv, π, c, -, hgen, hc, hharm, hne⟩ :=
    exists_nonzero_harmonicCocycle_multiplicative_int
  exact fun hT ↦ hne (hT.eq_zero_of_isHarmonicCocycle hgen hc hharm)

/-- Positive witness for finite groups: if `G : Type u` is finite and generated by `gen : α → G`,
then every harmonic linear-isometric $1$-cocycle on `G` into a Hilbert space in `Type u` vanishes
identically. -/
theorem forall_isHarmonicCocycle_eq_zero_of_finite {G : Type u} {α : Type*}
    [Group G] [Finite G] [Fintype α] {gen : α → G}
    (hgen : Subgroup.closure (Set.range gen) = ⊤) {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {π : G →* (H ≃ₗᵢ[ℝ] H)} {c : G → H}
    (hc : IsLinearIsometricCocycle π c) (hharm : IsHarmonicCocycle gen c) : c = 0 :=
  (hasPropertyFH_of_finite (G := G)).eq_zero_of_isHarmonicCocycle hgen hc hharm

/-- Concrete nontrivial witness: `Equiv.Perm Bool` satisfies the harmonic $1$-cocycle vanishing
criterion on the symmetric generator `Equiv.swap false true`, hence has `HasPropertyT` via
`Group.hasPropertyT_of_forall_isHarmonicCocycle_eq_zero`. -/
theorem hasPropertyT_perm_bool_via_harmonicCocycle : HasPropertyT (Equiv.Perm Bool) := by
  let s : Equiv.Perm Bool := Equiv.swap false true
  let gen : Unit → Equiv.Perm Bool := fun _ ↦ s
  let inv : Unit ≃ Unit := Equiv.refl Unit
  have hinv : ∀ a : Unit, gen (inv a) = (gen a)⁻¹ := fun _ ↦ by
    simp [gen, inv, s, Equiv.swap_inv]
  have hgen : Subgroup.closure (Set.range gen) = ⊤ := by
    rw [eq_top_iff]
    intro σ _
    cases hf : σ false
    · have h1 : σ = 1 := by
        ext b
        cases b with
        | false => exact hf
        | true =>
          cases ht : σ true with
          | false => exact absurd (σ.injective (ht.trans hf.symm)) (by decide)
          | true => rfl
      rw [h1]
      exact Subgroup.one_mem _
    · have hs : σ = s := by
        ext b
        cases b with
        | false => simpa [s] using hf
        | true =>
          cases ht : σ true with
          | false => rfl
          | true => exact absurd (σ.injective (ht.trans hf.symm)) (by decide)
      rw [hs]
      exact Subgroup.subset_closure ⟨(), rfl⟩
  refine hasPropertyT_of_forall_isHarmonicCocycle_eq_zero gen inv hinv hgen ?_
  intro H _ _ _ π c hc hharm
  have hs0 : c s = 0 := by
    have hsum := isHarmonicCocycle_iff.mp hharm
    simpa [gen] using hsum
  exact isLinearIsometricCocycle_eq_zero_of_gen hgen hc fun _ ↦ hs0

end Witnesses

end Group
