module

public import PaperLib.GroupTheory.AsymptoticRigidity.ShalomProductVanish
public import Mathlib.Analysis.InnerProductSpace.Completion
public import Mathlib.GroupTheory.Finiteness
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import TauCeti.GroupTheory.Amenable.DiscreteFoelner

/-!
# Nonvanishing Reduced 1-Cohomology for Infinite Finitely Generated Amenable Groups

We prove the Mok--Shalom / Erschler--Ozawa Hilbert-ultrapower construction showing that every
infinite finitely generated discrete amenable group `Q` has nontrivial reduced 1-cohomology:

- `Group.BurgerMozes.exists_nonvanishing_reducedCocycle_of_infinite_fg_amenable`:
  there exist a complete real Hilbert space `ℋ`, an orthogonal representation
  `σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ)`, a 1-cocycle `b : Q → ℋ`, and a nonempty finite subset `S : Finset Q`
  with `1 ≤ ∑ s ∈ S, ‖b s - (σ s w - w)‖ ^ 2` for every `w : ℋ`.
-/

@[expose] public section

open Filter Topology
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Group.BurgerMozes

section NonvanishingCocycleAmenable

private lemma linearIsometryEquiv_mul_apply {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (U V : ℋ ≃ₗᵢ[ℝ] ℋ) (x : ℋ) : (U * V) x = U (V x) := rfl

private lemma linearIsometryEquiv_one_apply {ℋ : Type*} [NormedAddCommGroup ℋ]
    [InnerProductSpace ℝ ℋ] (x : ℋ) : (1 : ℋ ≃ₗᵢ[ℝ] ℋ) x = x := rfl

/-- Bounded sequences in a real Hilbert space, equipped with an ultrafilter pre-inner product. -/
@[ext]
private structure UltraSeq (E : Type) [NormedAddCommGroup E] where
  seq : ℕ → E
  bdd : ∃ C : ℝ, ∀ n : ℕ, ‖seq n‖ ≤ C

private def ultraSeqAdd {E : Type} [NormedAddCommGroup E] (x y : UltraSeq E) : UltraSeq E :=
  ⟨fun n ↦ x.seq n + y.seq n, by
    obtain ⟨Cx, hCx⟩ := x.bdd; obtain ⟨Cy, hCy⟩ := y.bdd
    exact ⟨Cx + Cy, fun n ↦ (norm_add_le _ _).trans (add_le_add (hCx n) (hCy n))⟩⟩

private def ultraSeqZero {E : Type} [NormedAddCommGroup E] : UltraSeq E :=
  ⟨fun _ ↦ 0, ⟨0, fun _ ↦ by simp⟩⟩

private def ultraSeqNeg {E : Type} [NormedAddCommGroup E] (x : UltraSeq E) : UltraSeq E :=
  ⟨fun n ↦ -x.seq n, by
    obtain ⟨Cx, hCx⟩ := x.bdd; exact ⟨Cx, fun n ↦ by simpa using hCx n⟩⟩

private def ultraSeqSub {E : Type} [NormedAddCommGroup E] (x y : UltraSeq E) : UltraSeq E :=
  ⟨fun n ↦ x.seq n - y.seq n, by
    obtain ⟨Cx, hCx⟩ := x.bdd; obtain ⟨Cy, hCy⟩ := y.bdd
    exact ⟨Cx + Cy, fun n ↦ (norm_sub_le _ _).trans (add_le_add (hCx n) (hCy n))⟩⟩

private def ultraSeqSMul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℝ) (x : UltraSeq E) : UltraSeq E :=
  ⟨fun n ↦ r • x.seq n, by
    obtain ⟨Cx, hCx⟩ := x.bdd
    exact ⟨|r| * Cx, fun n ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hCx n) (abs_nonneg r)⟩⟩

private instance instZeroUltraSeq {E : Type} [NormedAddCommGroup E] : Zero (UltraSeq E) :=
  ⟨ultraSeqZero⟩

private instance instAddUltraSeq {E : Type} [NormedAddCommGroup E] : Add (UltraSeq E) :=
  ⟨ultraSeqAdd⟩

private instance instNegUltraSeq {E : Type} [NormedAddCommGroup E] : Neg (UltraSeq E) :=
  ⟨ultraSeqNeg⟩

private instance instSubUltraSeq {E : Type} [NormedAddCommGroup E] : Sub (UltraSeq E) :=
  ⟨ultraSeqSub⟩

private instance instAddCommGroupUltraSeq {E : Type} [NormedAddCommGroup E] :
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

private instance instModuleUltraSeq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] :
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

private def leftRegToFun {Q : Type} [Group Q] (g : Q) (v : lp (fun _ : Q ↦ ℝ) 2) :
    lp (fun _ : Q ↦ ℝ) 2 :=
  ⟨fun q ↦ v (g⁻¹ * q), by
    refine memℓp_gen ?_
    have h1 := (lp.memℓp v).summable (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)
    exact (Equiv.mulLeft g⁻¹).summable_iff.mpr h1⟩

private def leftRegEquiv {Q : Type} [Group Q] (g : Q) :
    lp (fun _ : Q ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : Q ↦ ℝ) 2 where
  toFun := leftRegToFun g
  invFun := leftRegToFun g⁻¹
  left_inv v := by
    ext q; change v (g⁻¹ * ((g⁻¹)⁻¹ * q)) = v q; rw [inv_inv, inv_mul_cancel_left]
  right_inv v := by
    ext q; change v ((g⁻¹)⁻¹ * (g⁻¹ * q)) = v q; rw [inv_inv, mul_inv_cancel_left]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' v := by
    change ‖leftRegToFun g v‖ = ‖v‖
    have hsq : ‖leftRegToFun g v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        lp.inner_eq_tsum, lp.inner_eq_tsum]
      exact (Equiv.mulLeft g⁻¹).tsum_eq (fun q ↦ ⟪v q, v q⟫)
    nlinarith [norm_nonneg (leftRegToFun g v), norm_nonneg v]

private def leftRegRep (Q : Type) [Group Q] :
    Q →* (lp (fun _ : Q ↦ ℝ) 2 ≃ₗᵢ[ℝ] lp (fun _ : Q ↦ ℝ) 2) where
  toFun := leftRegEquiv
  map_one' := by ext v q; change v ((1 : Q)⁻¹ * q) = v q; simp
  map_mul' g h := by
    ext v q; change v ((g * h)⁻¹ * q) = v (h⁻¹ * (g⁻¹ * q))
    rw [mul_inv_rev, mul_assoc]

private lemma leftReg_foelner_vec {Q : Type} [Group Q] [DecidableEq Q]
    (F : Finset Q) (hF : F.Nonempty) :
    let v : lp (fun _ : Q ↦ ℝ) 2 :=
      ((F.card : ℝ)⁻¹.sqrt) • ∑ q ∈ F, lp.single 2 q (1 : ℝ)
    ‖v‖ = 1 ∧
      ∀ g : Q, ‖leftRegRep Q g v - v‖ ^ 2 = ((symmDiff (g • F) F).card : ℝ) / (F.card : ℝ) := by
  let v : lp (fun _ : Q ↦ ℝ) 2 :=
    ((F.card : ℝ)⁻¹.sqrt) • ∑ q ∈ F, lp.single 2 q (1 : ℝ)
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hF.card_pos
  have hv_apply : ∀ q : Q, v q = if q ∈ F then (F.card : ℝ)⁻¹.sqrt else 0 := fun q ↦ by
    have hsm : v q = (F.card : ℝ)⁻¹.sqrt * (∑ x ∈ F, lp.single (E := fun _ : Q ↦ ℝ) 2 x 1) q :=
      rfl
    rw [hsm]
    have hsum : ∀ T : Finset Q, (∑ x ∈ T, lp.single (E := fun _ : Q ↦ ℝ) 2 x (1 : ℝ)) q =
        ∑ x ∈ T, (lp.single (E := fun _ : Q ↦ ℝ) 2 x (1 : ℝ)) q := fun T ↦ by
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sum_cons, lp.coeFn_add, Pi.add_apply, ih]
    rw [hsum F]
    have hite : ∀ x : Q, (lp.single (E := fun _ : Q ↦ ℝ) 2 x (1 : ℝ)) q =
        if x = q then 1 else 0 := fun x ↦ by
      by_cases hxq : x = q
      · subst hxq; simp
      · simp [hxq]
    simp_rw [hite, Finset.sum_ite_eq']
    split_ifs <;> simp
  have hv_norm : ‖v‖ = 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
      have hterm : ∀ q : Q, ⟪v q, v q⟫ = if q ∈ F then (F.card : ℝ)⁻¹ else 0 := fun q ↦ by
        rw [hv_apply q]
        split_ifs
        · change (F.card : ℝ)⁻¹.sqrt * (F.card : ℝ)⁻¹.sqrt = (F.card : ℝ)⁻¹
          exact Real.mul_self_sqrt (by positivity)
        · simp
      rw [tsum_congr hterm, tsum_eq_sum (s := F) (fun q hq ↦ by simp [hq])]
      simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
      field_simp
    nlinarith [norm_nonneg v]
  refine ⟨hv_norm, fun g ↦ ?_⟩
  rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
  have hterm : ∀ q : Q, ⟪(leftRegRep Q g v - v) q, (leftRegRep Q g v - v) q⟫ =
      if q ∈ symmDiff (g • F) F then (F.card : ℝ)⁻¹ else 0 := fun q ↦ by
    have hmem : g⁻¹ * q ∈ F ↔ q ∈ g • F := by
      simp only [Finset.mem_smul_finset, smul_eq_mul]
      exact ⟨fun h ↦ ⟨g⁻¹ * q, h, mul_inv_cancel_left g q⟩,
        fun ⟨y, hy, hyq⟩ ↦ by rwa [← hyq, inv_mul_cancel_left]⟩
    change (v (g⁻¹ * q) - v q) * (v (g⁻¹ * q) - v q) = _
    rw [hv_apply (g⁻¹ * q), hv_apply q]
    by_cases h1 : q ∈ g • F <;> by_cases h2 : q ∈ F
    · simp [Finset.mem_symmDiff, hmem.mpr h1, h1, h2]
    · simp only [Finset.mem_symmDiff, hmem.mpr h1, h1, h2, ↓reduceIte, sub_zero, not_false_eq_true,
        and_self, true_or]
      exact Real.mul_self_sqrt (by positivity)
    · have hn : g⁻¹ * q ∉ F := fun h ↦ h1 (hmem.mp h)
      simp only [Finset.mem_symmDiff, hn, h1, h2, ↓reduceIte, zero_sub, mul_neg, neg_mul, neg_neg,
        not_false_eq_true, and_self, or_true]
      exact Real.mul_self_sqrt (by positivity)
    · have hn : g⁻¹ * q ∉ F := fun h ↦ h1 (hmem.mp h)
      simp [Finset.mem_symmDiff, hn, h1, h2]
  rw [tsum_congr hterm, tsum_eq_sum (s := symmDiff (g • F) F) (fun q hq ↦ by simp [hq])]
  simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Step 1 of the Mok--Shalom / Erschler--Ozawa construction: produce a sequence of vectors in
`ℓ²(Q)` with unit Dirichlet energy on `S` and vanishing Laplacian norm. -/
private lemma exists_almost_harmonic_seq
    {Q : Type} [Group Q] [Infinite Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [TauCeti.Amenable Q] (S : Finset Q) (hS_ne : S.Nonempty)
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set Q) = ⊤) :
    ∃ vn : ℕ → lp (fun _ : Q ↦ ℝ) 2,
      (∀ n : ℕ, ∑ s ∈ S, ‖leftRegRep Q s (vn n) - vn n‖ ^ 2 = 1) ∧
      (∀ n : ℕ, ‖∑ s ∈ S, (vn n - leftRegRep Q s (vn n))‖ ^ 2 < 1 / ((n : ℝ) + 1)) := by
  classical
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
  let E := lp (fun _ : Q ↦ ℝ) 2
  let reg : Q →* (E ≃ₗᵢ[ℝ] E) := leftRegRep Q
  let L : E →L[ℝ] E :=
    ∑ s ∈ S, (ContinuousLinearMap.id ℝ E - (reg s).toContinuousLinearEquiv.toContinuousLinearMap)
  have hL_apply : ∀ v : E, L v = ∑ s ∈ S, (v - reg s v) := fun v ↦ by
    dsimp [L]
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hL_sa : ∀ x y : E, ⟪L x, y⟫ = ⟪x, L y⟫ := fun x y ↦ by
    rw [hL_apply, hL_apply, sum_inner, inner_sum]
    have hinv : ∑ s ∈ S, ⟪x - reg s x, y⟫ = ∑ s ∈ S, ⟪x, y - reg s⁻¹ y⟫ :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [inner_sub_left, inner_sub_right, orth_inner_symm reg s x y]
    rw [hinv]
    refine Finset.sum_bij (fun s _ ↦ s⁻¹) (fun s hs ↦ hS_symm s hs)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun s hs ↦ ⟨s⁻¹, hS_symm s hs, inv_inv s⟩) (fun _ _ ↦ rfl)
  have hL_inner : ∀ v : E, 2 * ⟪L v, v⟫ = ∑ s ∈ S, ‖reg s v - v‖ ^ 2 := fun v ↦ by
    rw [hL_apply, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [norm_sub_sq_real, (reg s).norm_map, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm v (reg s v)]
    ring
  have hL_norm_sq : ∀ v : E, ‖L v‖ ^ 2 ≤ 2 * (S.card : ℝ) * ⟪L v, v⟫ := fun v ↦ by
    have h1 : ‖L v‖ ≤ ∑ s ∈ S, ‖reg s v - v‖ := by
      rw [hL_apply]
      calc ‖∑ s ∈ S, (v - reg s v)‖ ≤ ∑ s ∈ S, ‖v - reg s v‖ := norm_sum_le S _
        _ = ∑ s ∈ S, ‖reg s v - v‖ := Finset.sum_congr rfl fun s _ ↦ norm_sub_rev _ _
    have h2 : (∑ s ∈ S, ‖reg s v - v‖) ^ 2 ≤ (S.card : ℝ) * ∑ s ∈ S, ‖reg s v - v‖ ^ 2 := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun s ↦ ‖reg s v - v‖)
    rw [← hL_inner v] at h2
    have h3 : ‖L v‖ ^ 2 ≤ (∑ s ∈ S, ‖reg s v - v‖) ^ 2 := by
      nlinarith [norm_nonneg (L v)]
    linarith
  let A : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (1 / (4 * (S.card : ℝ))) • L
  have hIA : ContinuousLinearMap.id ℝ E - A = (1 / (4 * (S.card : ℝ))) • L := by
    dsimp [A]; abel
  have hIA_apply : ∀ v : E, (ContinuousLinearMap.id ℝ E - A) v =
      (1 / (4 * (S.card : ℝ))) • L v := fun v ↦ by
    rw [hIA]; rfl
  have hA_sa : ∀ x y : E, ⟪A x, y⟫ = ⟪x, A y⟫ := fun x y ↦ by
    change ⟪x - (1 / (4 * (S.card : ℝ))) • L x, y⟫ = ⟪x, y - (1 / (4 * (S.card : ℝ))) • L y⟫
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
    calc (1 / (4 * (S.card : ℝ))) ^ 2 * ‖L v‖ ^ 2
        ≤ (1 / (4 * (S.card : ℝ))) ^ 2 * (2 * (S.card : ℝ) * ⟪L v, v⟫) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (1 / (8 * (S.card : ℝ))) * ⟪L v, v⟫ := by field_simp; ring
      _ = (1 / 2 : ℝ) * ((1 / (4 * (S.card : ℝ))) * ⟪L v, v⟫) := by ring
  have hA_pos : ∀ v : E, (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ ⟪A v, v⟫ := fun v ↦ by
    have hLle : ⟪L v, v⟫ ≤ 2 * (S.card : ℝ) * ‖v‖ ^ 2 := by
      have hsum : ∑ s ∈ S, ‖reg s v - v‖ ^ 2 ≤ ∑ _s ∈ S, 4 * ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun s _ ↦ by
          have hd : ‖reg s v - v‖ ≤ 2 * ‖v‖ := by
            calc ‖reg s v - v‖ ≤ ‖reg s v‖ + ‖v‖ := norm_sub_le _ _
              _ = 2 * ‖v‖ := by rw [(reg s).norm_map]; ring
          nlinarith [norm_nonneg (reg s v - v), norm_nonneg v]
      rw [← hL_inner v, Finset.sum_const, nsmul_eq_mul] at hsum
      linarith
    have h1 : ⟪A v, v⟫ = ‖v‖ ^ 2 - (1 / (4 * (S.card : ℝ))) * ⟪L v, v⟫ := by
      change ⟪v - (1 / (4 * (S.card : ℝ))) • L v, v⟫ = _
      rw [inner_sub_left, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq]
    rw [h1]
    have h2 : (1 / (4 * (S.card : ℝ))) * ⟪L v, v⟫ ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      calc (1 / (4 * (S.card : ℝ))) * ⟪L v, v⟫
          ≤ (1 / (4 * (S.card : ℝ))) * (2 * (S.card : ℝ) * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hLle (by positivity)
        _ = (1 / 2 : ℝ) * ‖v‖ ^ 2 := by field_simp; ring
    linarith
  have hA_norm : ‖A‖ ≤ 1 := by
    have hA_apply : ∀ v : E, A v = (3 / 4 : ℝ) • v +
        (1 / (4 * (S.card : ℝ))) • ∑ s ∈ S, reg s v := fun v ↦ by
      change v - (1 / (4 * (S.card : ℝ))) • L v = _
      rw [hL_apply, Finset.sum_sub_distrib, Finset.sum_const, smul_sub]
      have hcard : S.card • v = (S.card : ℝ) • v := by rw [Nat.cast_smul_eq_nsmul]
      rw [hcard, smul_smul]
      have h4 : (1 / (4 * (S.card : ℝ))) * (S.card : ℝ) = 1 / 4 := by field_simp
      rw [h4]; module
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [hA_apply]
    have hsum : ‖∑ s ∈ S, reg s v‖ ≤ (S.card : ℝ) * ‖v‖ := by
      calc ‖∑ s ∈ S, reg s v‖ ≤ ∑ s ∈ S, ‖reg s v‖ := norm_sum_le S _
        _ = ∑ _s ∈ S, ‖v‖ := Finset.sum_congr rfl fun s _ ↦ (reg s).norm_map v
        _ = (S.card : ℝ) * ‖v‖ := by rw [Finset.sum_const, nsmul_eq_mul]
    calc ‖(3 / 4 : ℝ) • v + (1 / (4 * (S.card : ℝ))) • ∑ s ∈ S, reg s v‖
        ≤ ‖(3 / 4 : ℝ) • v‖ + ‖(1 / (4 * (S.card : ℝ))) • ∑ s ∈ S, reg s v‖ := norm_add_le _ _
      _ = (3 / 4) * ‖v‖ + (1 / (4 * (S.card : ℝ))) * ‖∑ s ∈ S, reg s v‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
            Real.norm_of_nonneg (by positivity)]
      _ ≤ (3 / 4) * ‖v‖ + (1 / (4 * (S.card : ℝ))) * ((S.card : ℝ) * ‖v‖) := by gcongr
      _ = 1 * ‖v‖ := by field_simp; ring
  have hker_IA : ∀ v : E, (ContinuousLinearMap.id ℝ E - A) v = 0 → v = 0 := fun v hv ↦ by
    have hLv : ⟪L v, v⟫ = 0 := by
      have h0 : ⟪(ContinuousLinearMap.id ℝ E - A) v, v⟫ = 0 := by rw [hv, inner_zero_left]
      rw [hIA_apply, inner_smul_left, conj_trivial] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    have hS_fix : ∀ s ∈ S, reg s v = v := fun s hs ↦ by
      have hsum : ∑ t ∈ S, ‖reg t v - v‖ ^ 2 = 0 := by rw [← hL_inner v, hLv, mul_zero]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hsum s hs
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    have hQ_fix : ∀ g : Q, reg g v = v := fun g ↦ by
      have hg : g ∈ Subgroup.closure (S : Set Q) := by rw [hS_gen]; trivial
      refine Subgroup.closure_induction (fun s hs ↦ hS_fix s hs) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_mul, linearIsometryEquiv_mul_apply, hb, ha])
        (fun a _ ha ↦ by
          have := congrArg (reg a⁻¹) ha
          rw [← linearIsometryEquiv_mul_apply, ← map_mul, inv_mul_cancel, map_one] at this
          exact this.symm) hg
    have hconst : ∀ q : Q, v q = v 1 := fun q ↦ by
      have h1 := congrArg (fun u : E ↦ u 1) (hQ_fix q⁻¹)
      change v ((q⁻¹)⁻¹ * 1) = v 1 at h1
      simpa using h1
    have hv1 : v 1 = 0 := by
      by_contra hne
      have hpos : 0 < ‖v 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      have hsum := lp.summable_inner (𝕜 := ℝ) v v
      obtain ⟨F, hF⟩ : ∃ F : Finset Q, ∑ q ∈ F, ‖v q‖ ^ 2 > ‖v‖ ^ 2 := by
        obtain ⟨n, hn⟩ := exists_nat_gt (‖v‖ ^ 2 / ‖v 1‖ ^ 2)
        obtain ⟨F, hFcard⟩ := Infinite.exists_subset_card_eq Q n
        refine ⟨F, ?_⟩
        calc ∑ q ∈ F, ‖v q‖ ^ 2 = ∑ _q ∈ F, ‖v 1‖ ^ 2 :=
              Finset.sum_congr rfl fun q _ ↦ by rw [hconst q]
          _ = (n : ℝ) * ‖v 1‖ ^ 2 := by rw [Finset.sum_const, hFcard, nsmul_eq_mul]
          _ > ‖v‖ ^ 2 := (div_lt_iff₀ hpos).mp hn
      have hle : ∑ q ∈ F, ‖v q‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
        simpa only [real_inner_self_eq_norm_sq] using
          hsum.sum_le_tsum F (fun _ _ ↦ real_inner_self_nonneg)
      linarith
    ext q; rw [hconst q, hv1]; rfl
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
    have hdense := dense_range_of_selfAdjoint_inj (ContinuousLinearMap.id ℝ E - A) hIA_sa hker_IA
    have hrange : ∀ x : E,
        Tendsto (fun k : ℕ ↦ ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖) atTop (𝓝 0) := by
      intro x
      have hsum :
          Summable (fun k : ℕ ↦ ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ ^ 2) := by
        refine summable_of_sum_range_le (c := ‖x‖ ^ 2 / 2) (fun _ ↦ sq_nonneg _) fun N ↦ ?_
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
        have htel : ∑ k ∈ Finset.range N, (‖(A ^ k) x‖ ^ 2 - ‖(A ^ (k + 1)) x‖ ^ 2) =
            ‖x‖ ^ 2 - ‖(A ^ N) x‖ ^ 2 := by
          simpa using sum_range_sub_eq (fun k ↦ ‖(A ^ k) x‖ ^ 2) N
        have hle2 : 2 * ∑ k ∈ Finset.range N,
              ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ ^ 2 ≤
            ‖x‖ ^ 2 - ‖(A ^ N) x‖ ^ 2 := by
          rw [Finset.mul_sum, ← htel]
          exact Finset.sum_le_sum fun k _ ↦ hstep k
        nlinarith [sq_nonneg ‖(A ^ N) x‖]
      have hsq0 := hsum.tendsto_atTop_zero
      have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq0
      simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
    intro v
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨u, ⟨x, rfl⟩, hux⟩ := Metric.mem_closure_iff.mp (hdense v) (ε / 2) (half_pos hε)
    rw [dist_eq_norm] at hux
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hrange x)) (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    have hAk_norm : ‖A ^ k‖ ≤ 1 := opNorm_pow_le_one hA_norm k
    have h1 : ‖(A ^ k) (v - (ContinuousLinearMap.id ℝ E - A) x)‖ < ε / 2 := by
      calc ‖(A ^ k) (v - (ContinuousLinearMap.id ℝ E - A) x)‖
          ≤ ‖A ^ k‖ * ‖v - (ContinuousLinearMap.id ℝ E - A) x‖ := (A ^ k).le_opNorm _
        _ ≤ 1 * ‖v - (ContinuousLinearMap.id ℝ E - A) x‖ :=
            mul_le_mul_of_nonneg_right hAk_norm (norm_nonneg _)
        _ < ε / 2 := by simpa using hux
    have h2 : ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ < ε / 2 := by
      have := hN k hk
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    calc ‖(A ^ k) v‖ = ‖(A ^ k) (v - (ContinuousLinearMap.id ℝ E - A) x) +
          (A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ ‖(A ^ k) (v - (ContinuousLinearMap.id ℝ E - A) x)‖ +
          ‖(A ^ k) ((ContinuousLinearMap.id ℝ E - A) x)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  have hseq : ∀ n : ℕ, ∃ v : E,
      (∑ s ∈ S, ‖reg s v - v‖ ^ 2 = 1) ∧ ‖L v‖ ^ 2 < 1 / ((n : ℝ) + 1) := fun n ↦ by
    let δ : ℝ := 1 / (2 * (S.card : ℝ) * ((n : ℝ) + 1))
    have hδ_pos : 0 < δ := by positivity
    obtain ⟨F, hFne, hF⟩ := (TauCeti.amenable_iff_exists_finset.mp ‹TauCeti.Amenable Q›)
      S (δ / 4) (by positivity)
    obtain ⟨hξ_norm0, hξ_diff0⟩ := leftReg_foelner_vec F hFne
    let ξ : E := ((F.card : ℝ)⁻¹.sqrt) • ∑ q ∈ F, lp.single 2 q (1 : ℝ)
    have hξ_norm : ‖ξ‖ = 1 := hξ_norm0
    have hξ_diff : ∀ g : Q, ‖reg g ξ - ξ‖ ^ 2 = ((symmDiff (g • F) F).card : ℝ) / (F.card : ℝ) :=
      hξ_diff0
    let bseq : ℕ → ℝ := fun k ↦ ⟪(ContinuousLinearMap.id ℝ E - A) ((A ^ k) ξ), (A ^ k) ξ⟫
    have hb0 : bseq 0 < δ / 4 := by
      have h1 : bseq 0 = (1 / (8 * (S.card : ℝ))) * ∑ s ∈ S, ‖reg s ξ - ξ‖ ^ 2 := by
        change ⟪(ContinuousLinearMap.id ℝ E - A) ξ, ξ⟫ = _
        rw [hIA_apply, inner_smul_left, conj_trivial, ← hL_inner ξ]
        field_simp; ring
      rw [h1]
      have hsum : ∑ s ∈ S, ‖reg s ξ - ξ‖ ^ 2 ≤ (S.card : ℝ) * (δ / 4) := by
        calc ∑ s ∈ S, ‖reg s ξ - ξ‖ ^ 2
            = ∑ s ∈ S, ((symmDiff (s • F) F).card : ℝ) / (F.card : ℝ) :=
              Finset.sum_congr rfl fun s _ ↦ hξ_diff s
          _ ≤ ∑ _s ∈ S, (δ / 4) := Finset.sum_le_sum fun s hs ↦ by
              have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
              exact ((div_lt_iff₀ hFpos).mpr (hF s hs)).le
          _ = (S.card : ℝ) * (δ / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      calc (1 / (8 * (S.card : ℝ))) * ∑ s ∈ S, ‖reg s ξ - ξ‖ ^ 2
          ≤ (1 / (8 * (S.card : ℝ))) * ((S.card : ℝ) * (δ / 4)) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = δ / 32 := by field_simp; ring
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
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (hAk_tendsto ξ)) (1 / 2) (by norm_num)
    have hAN : ‖(A ^ N) ξ‖ < 1 / 2 := by
      have := hN N le_rfl
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
    have hsum_gt : (1 / 4 : ℝ) < ∑ k ∈ Finset.range N, bseq k := by
      have htel : ‖ξ‖ ^ 2 - ‖(A ^ N) ξ‖ ^ 2 =
          ∑ k ∈ Finset.range N, (‖(A ^ k) ξ‖ ^ 2 - ‖(A ^ (k + 1)) ξ‖ ^ 2) := by
        simpa using (sum_range_sub_eq (fun k ↦ ‖(A ^ k) ξ‖ ^ 2) N).symm
      have hle : ‖ξ‖ ^ 2 - ‖(A ^ N) ξ‖ ^ 2 ≤ 2 * ∑ k ∈ Finset.range N, bseq k := by
        rw [htel, Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ by
          have hsucc : (A ^ (k + 1)) ξ = A ((A ^ k) ξ) := by rw [pow_succ']; rfl
          rw [hsucc]
          exact (henergy ((A ^ k) ξ)).2
      rw [hξ_norm] at hle
      nlinarith [norm_nonneg ((A ^ N) ξ)]
    have hex_k : ∃ k ∈ Finset.range N, bseq k - bseq (k + 1) < δ * bseq k := by
      by_contra hall
      push Not at hall
      have hsum_le : δ * ∑ k ∈ Finset.range N, bseq k ≤ bseq 0 - bseq N := by
        rw [Finset.mul_sum]
        calc ∑ k ∈ Finset.range N, δ * bseq k
            ≤ ∑ k ∈ Finset.range N, (bseq k - bseq (k + 1)) := Finset.sum_le_sum hall
          _ = bseq 0 - bseq N := sum_range_sub_eq bseq N
      have hbN_nonneg : 0 ≤ bseq N := hIA_nonneg _
      nlinarith
    obtain ⟨k, -, hk⟩ := hex_k
    let z : E := (A ^ k) ξ
    have hz_ne : z ≠ 0 := by
      have hA_inj : ∀ u : E, A u = 0 → u = 0 := fun u hu ↦ by
        have h1 := hA_pos u
        rw [hu, inner_zero_left] at h1
        exact norm_eq_zero.mp (by nlinarith [norm_nonneg u])
      have hAk_inj : ∀ m (u : E), (A ^ m) u = 0 → u = 0 := fun m ↦ by
        induction m with
        | zero => intro u hu; exact hu
        | succ m ih =>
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
      have hb_eq : bseq k = (1 / (4 * (S.card : ℝ))) * ⟪L z, z⟫ := by
        change ⟪(ContinuousLinearMap.id ℝ E - A) z, z⟫ = _
        rw [hIA_apply, inner_smul_left, conj_trivial]
      have hLz_pos : 0 < ⟪L z, z⟫ := by
        have : 0 < (1 / (4 * (S.card : ℝ))) * ⟪L z, z⟫ := by linarith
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
      have hIA_eq : ‖(ContinuousLinearMap.id ℝ E - A) z‖ ^ 2 =
          (1 / (4 * (S.card : ℝ))) ^ 2 * ‖L z‖ ^ 2 := by
        rw [hIA_apply, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      have hb_eq : bseq k = (1 / (4 * (S.card : ℝ))) * ⟪L z, z⟫ := by
        change ⟪(ContinuousLinearMap.id ℝ E - A) z, z⟫ = _
        rw [hIA_apply, inner_smul_left, conj_trivial]
      rw [hIA_eq, hb_eq] at hIA_z
      have hLz_bound : ‖L z‖ ^ 2 < 4 * (S.card : ℝ) * δ * ⟪L z, z⟫ := by
        have hpos4 : 0 < 4 * (S.card : ℝ) := by positivity
        have hmul := mul_lt_mul_of_pos_left hIA_z (sq_pos_of_pos hpos4)
        have hL1 :
            (4 * (S.card : ℝ)) ^ 2 * ((1 / (4 * (S.card : ℝ))) ^ 2 * ‖L z‖ ^ 2) = ‖L z‖ ^ 2 := by
          field_simp
        have hR1 : (4 * (S.card : ℝ)) ^ 2 * (δ * (1 / (4 * (S.card : ℝ)) * ⟪L z, z⟫)) =
            4 * (S.card : ℝ) * δ * ⟪L z, z⟫ := by
          field_simp
        linarith
      have hLz_ne : ⟪L z, z⟫ ≠ 0 := by linarith
      calc (2 * ⟪L z, z⟫)⁻¹ * ‖L z‖ ^ 2
          < (2 * ⟪L z, z⟫)⁻¹ * (4 * (S.card : ℝ) * δ * ⟪L z, z⟫) :=
            mul_lt_mul_of_pos_left hLz_bound (inv_pos.mpr h2L_pos)
        _ = 2 * (S.card : ℝ) * δ := by field_simp; ring
        _ = 1 / ((n : ℝ) + 1) := by dsimp [δ]; field_simp
  choose vn hvn_sum hvn_L using hseq
  refine ⟨vn, hvn_sum, fun n ↦ ?_⟩
  simpa only [hL_apply] using hvn_L n

/-- Step 2 of the Mok--Shalom / Erschler--Ozawa construction: take a Hilbert ultrapower along a
nonprincipal ultrafilter to turn an almost-harmonic sequence into a nonvanishing reduced
1-cocycle. -/
private lemma exists_cocycle_of_almost_harmonic_seq
    {Q : Type} [Group Q] (S : Finset Q)
    (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_gen : Subgroup.closure (S : Set Q) = ⊤)
    (vn : ℕ → lp (fun _ : Q ↦ ℝ) 2)
    (hvn_sum : ∀ n : ℕ, ∑ s ∈ S, ‖leftRegRep Q s (vn n) - vn n‖ ^ 2 = 1)
    (hvn_L : ∀ n : ℕ, ‖∑ s ∈ S, (vn n - leftRegRep Q s (vn n))‖ ^ 2 < 1 / ((n : ℝ) + 1)) :
    ∃ (ℋ : Type) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℝ ℋ) (_ : CompleteSpace ℋ)
      (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (b : Q → ℋ),
      (∀ g h : Q, b (g * h) = b g + σ g (b h)) ∧
      (∀ w : ℋ, 1 ≤ ∑ s ∈ S, ‖b s - (σ s w - w)‖ ^ 2) := by
  let E := lp (fun _ : Q ↦ ℝ) 2
  let reg : Q →* (E ≃ₗᵢ[ℝ] E) := leftRegRep Q
  let L : E →L[ℝ] E :=
    ∑ s ∈ S, (ContinuousLinearMap.id ℝ E - (reg s).toContinuousLinearEquiv.toContinuousLinearMap)
  have hL_apply : ∀ v : E, L v = ∑ s ∈ S, (v - reg s v) := fun v ↦ by
    dsimp [L]
    rw [FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl
  have hL_sa : ∀ x y : E, ⟪L x, y⟫ = ⟪x, L y⟫ := fun x y ↦ by
    rw [hL_apply, hL_apply, sum_inner, inner_sum]
    have hinv : ∑ s ∈ S, ⟪x - reg s x, y⟫ = ∑ s ∈ S, ⟪x, y - reg s⁻¹ y⟫ :=
      Finset.sum_congr rfl fun s _ ↦ by
        rw [inner_sub_left, inner_sub_right, orth_inner_symm reg s x y]
    rw [hinv]
    refine Finset.sum_bij (fun s _ ↦ s⁻¹) (fun s hs ↦ hS_symm s hs)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun s hs ↦ ⟨s⁻¹, hS_symm s hs, inv_inv s⟩) (fun _ _ ↦ rfl)
  have hL_inner : ∀ v : E, 2 * ⟪L v, v⟫ = ∑ s ∈ S, ‖reg s v - v‖ ^ 2 := fun v ↦ by
    rw [hL_apply, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [norm_sub_sq_real, (reg s).norm_map, inner_sub_left, real_inner_self_eq_norm_sq,
      real_inner_comm v (reg s v)]
    ring
  have hbn_bdd : ∀ q : Q, ∃ C : ℝ, ∀ n : ℕ, ‖reg q (vn n) - vn n‖ ≤ C := fun q ↦ by
    have hq : q ∈ Subgroup.closure (S : Set Q) := by rw [hS_gen]; trivial
    refine Subgroup.closure_induction
      (fun s hs ↦ ⟨1, fun n ↦ ?_⟩)
      ⟨0, fun n ↦ by simp⟩
      (fun a b _ _ ⟨Ca, hCa⟩ ⟨Cb, hCb⟩ ↦ ⟨Ca + Cb, fun n ↦ ?_⟩)
      (fun a _ ⟨Ca, hCa⟩ ↦ ⟨Ca, fun n ↦ ?_⟩) hq
    · have hle : ‖reg s (vn n) - vn n‖ ^ 2 ≤ 1 := by
        rw [← hvn_sum n]
        exact Finset.single_le_sum (f := fun t ↦ ‖reg t (vn n) - vn n‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) hs
      nlinarith [norm_nonneg (reg s (vn n) - vn n)]
    · have h1 : reg (a * b) (vn n) - vn n =
          (reg a (vn n) - vn n) + reg a (reg b (vn n) - vn n) := by
        rw [map_mul, linearIsometryEquiv_mul_apply, map_sub]; abel
      rw [h1]
      calc ‖(reg a (vn n) - vn n) + reg a (reg b (vn n) - vn n)‖
          ≤ ‖reg a (vn n) - vn n‖ + ‖reg a (reg b (vn n) - vn n)‖ := norm_add_le _ _
        _ = ‖reg a (vn n) - vn n‖ + ‖reg b (vn n) - vn n‖ := by rw [(reg a).norm_map]
        _ ≤ Ca + Cb := add_le_add (hCa n) (hCb n)
    · have h1 : ‖reg a⁻¹ (vn n) - vn n‖ = ‖reg a (vn n) - vn n‖ := by
        rw [← (reg a).norm_map, map_sub, ← linearIsometryEquiv_mul_apply, ← map_mul,
          mul_inv_cancel, map_one, linearIsometryEquiv_one_apply, norm_sub_rev]
      rw [h1]; exact hCa n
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
  let ℋ : Type := UniformSpace.Completion (UltraSeq E)
  let σpreFun : Q → UltraSeq E → UltraSeq E := fun g x ↦
    ⟨fun n ↦ reg g (x.seq n), by
      obtain ⟨C, hC⟩ := x.bdd
      exact ⟨C, fun n ↦ by rw [(reg g).norm_map]; exact hC n⟩⟩
  have hσpreFun_norm : ∀ (g : Q) (x : UltraSeq E), ‖σpreFun g x‖ = ‖x‖ := fun g x ↦ by
    have hsq : ‖σpreFun g x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      exact congrArg (limUnder 𝒰) (funext fun n ↦ (reg g).inner_map_map (x.seq n) (x.seq n))
    nlinarith [norm_nonneg (σpreFun g x), norm_nonneg x]
  let σpre : Q → (UltraSeq E →L[ℝ] UltraSeq E) := fun g ↦
    LinearMap.mkContinuous
      { toFun := σpreFun g
        map_add' := fun x y ↦ UltraSeq.ext (funext fun n ↦ map_add (reg g) (x.seq n) (y.seq n))
        map_smul' := fun r x ↦ UltraSeq.ext (funext fun n ↦ map_smul (reg g) r (x.seq n)) }
      1
      (fun x ↦ by rw [one_mul]; exact (hσpreFun_norm g x).le)
  have hσpre_norm : ∀ (g : Q) (x : UltraSeq E), ‖σpre g x‖ = ‖x‖ := hσpreFun_norm
  let σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ) :=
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
                UniformSpace.Completion.norm_coe, hσpre_norm]) }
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
  let bpre : Q → UltraSeq E := fun q ↦ ⟨fun n ↦ reg q (vn n) - vn n, hbn_bdd q⟩
  let b : Q → ℋ := fun q ↦ (bpre q : ℋ)
  have hb_cocycle : ∀ g h : Q, b (g * h) = b g + σ g (b h) := fun g h ↦ by
    dsimp [b]
    change ((bpre (g * h) : ℋ)) = (bpre g : ℋ) + (σpre g).completion (bpre h : ℋ)
    rw [ContinuousLinearMap.completion_apply_coe, ← UniformSpace.Completion.coe_add]
    congr 1
    refine UltraSeq.ext (funext fun n ↦ ?_)
    change reg (g * h) (vn n) - vn n =
      (reg g (vn n) - vn n) + reg g (reg h (vn n) - vn n)
    rw [map_mul, linearIsometryEquiv_mul_apply, map_sub]; abel
  have hlower_coe : ∀ u : UltraSeq E, 1 ≤ ∑ s ∈ S, ‖b s - (σ s (u : ℋ) - (u : ℋ))‖ ^ 2 := by
    intro u
    obtain ⟨Cu, hCu⟩ := u.bdd
    have hterm_eq : ∀ s : Q, ‖b s - (σ s (u : ℋ) - (u : ℋ))‖ ^ 2 =
        limUnder 𝒰 (fun n ↦ ‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖ ^ 2) :=
      fun s ↦ by
        change ‖(bpre s : ℋ) - ((σpre s).completion (u : ℋ) - (u : ℋ))‖ ^ 2 = _
        rw [ContinuousLinearMap.completion_apply_coe, ← UniformSpace.Completion.coe_sub,
          ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe,
          ← real_inner_self_eq_norm_sq]
        exact congrArg (limUnder (𝒰 : Filter ℕ))
          (funext fun n ↦ real_inner_self_eq_norm_sq _)
    simp_rw [hterm_eq]
    have hbdd_s : ∀ s : Q, ∃ C : ℝ, ∀ n,
        |‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖ ^ 2| ≤ C := fun s ↦ by
      obtain ⟨Cb, hCb⟩ := hbn_bdd s
      refine ⟨(max Cb 0 + 2 * max Cu 0) ^ 2, fun n ↦ ?_⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖ ≤
          max Cb 0 + 2 * max Cu 0 := by
        calc ‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖
            ≤ ‖reg s (vn n) - vn n‖ + ‖reg s (u.seq n) - u.seq n‖ := norm_sub_le _ _
          _ ≤ ‖reg s (vn n) - vn n‖ + (‖reg s (u.seq n)‖ + ‖u.seq n‖) :=
              add_le_add le_rfl (norm_sub_le _ _)
          _ = ‖reg s (vn n) - vn n‖ + 2 * ‖u.seq n‖ := by rw [(reg s).norm_map]; ring
          _ ≤ max Cb 0 + 2 * max Cu 0 := by
              have := (hCb n).trans (le_max_left Cb 0)
              have := (hCu n).trans (le_max_left Cu 0)
              linarith
      nlinarith [norm_nonneg ((reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n))]
    have hsum_lim :
        Tendsto (fun n ↦ ∑ s ∈ S, ‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖ ^ 2) 𝒰
          (𝓝 (∑ s ∈ S,
            limUnder 𝒰 (fun n ↦ ‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖ ^ 2))) := by
      classical
      suffices ∀ T : Finset Q,
          Tendsto (fun n ↦ ∑ s ∈ T, ‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖ ^ 2) 𝒰
            (𝓝 (∑ s ∈ T,
              limUnder 𝒰
                (fun n ↦ ‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖ ^ 2))) from
        this S
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a T ha ih =>
        simp only [Finset.sum_insert ha]
        exact (ultraSeq_tendsto_limUnder (hbdd_s a).choose_spec 𝒰).add ih
    have hlow_n : ∀ n : ℕ, 1 - 4 * ‖L (vn n)‖ * max Cu 0 ≤
        ∑ s ∈ S, ‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖ ^ 2 := fun n ↦ by
      have hrewrite :
          ∑ s ∈ S, ‖(reg s (vn n) - vn n) - (reg s (u.seq n) - u.seq n)‖ ^ 2 =
            2 * ⟪L (vn n - u.seq n), vn n - u.seq n⟫ := by
        rw [hL_inner (vn n - u.seq n)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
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
  have hsum_cont : Continuous (fun w : ℋ ↦ ∑ s ∈ S, ‖b s - (σ s w - w)‖ ^ 2) := by
    classical
    suffices ∀ T : Finset Q, Continuous (fun w : ℋ ↦ ∑ s ∈ T, ‖b s - (σ s w - w)‖ ^ 2) from
      this S
    intro T
    induction T using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a T ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((continuous_const.sub ((σ a).continuous.sub continuous_id)).norm.pow 2).add ih
  exact isClosed_le continuous_const hsum_cont

/-- Every infinite finitely generated discrete amenable group admits a nonvanishing reduced
1-cocycle in a real Hilbert space (bounded below by `1` on a finite generating set). -/
theorem exists_nonvanishing_reducedCocycle_of_infinite_fg_amenable
    {Q : Type} [Group Q] [Infinite Q] [Group.FG Q] [TopologicalSpace Q] [DiscreteTopology Q]
    [TauCeti.Amenable Q] :
    ∃ (ℋ : Type) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℝ ℋ) (_ : CompleteSpace ℋ)
      (σ : Q →* (ℋ ≃ₗᵢ[ℝ] ℋ)) (b : Q → ℋ) (S : Finset Q),
      S.Nonempty ∧
      (∀ g h : Q, b (g * h) = b g + σ g (b h)) ∧
      (∀ w : ℋ, 1 ≤ ∑ s ∈ S, ‖b s - (σ s w - w)‖ ^ 2) := by
  classical
  obtain ⟨S₀, hS₀_gen⟩ := ‹Group.FG Q›.out
  let S : Finset Q := S₀ ∪ S₀.image (·⁻¹) ∪ {1}
  have hS_ne : S.Nonempty := ⟨1, by simp [S]⟩
  have hS_symm : ∀ s ∈ S, s⁻¹ ∈ S := fun s hs ↦ by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hs ⊢
    rcases hs with (hs0 | ⟨t, ht, rfl⟩) | rfl
    · left; right; exact ⟨s, hs0, rfl⟩
    · left; left; simpa using ht
    · right; simp
  have hS_gen : Subgroup.closure (S : Set Q) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Subsemigroup.closure (S₀ : Set Q) := by rw [hS₀_gen]; trivial
    exact Subsemigroup.closure_induction
      (fun y hy ↦ Subgroup.subset_closure (by simp [S, hy]))
      (fun _ _ _ _ ha hb ↦ Subgroup.mul_mem _ ha hb) hx
  obtain ⟨vn, hvn_sum, hvn_L⟩ := exists_almost_harmonic_seq S hS_ne hS_symm hS_gen
  obtain ⟨ℋ, h1, h2, h3, σ, b, hb_coc, hb_lb⟩ :=
    exists_cocycle_of_almost_harmonic_seq S hS_symm hS_gen vn hvn_sum hvn_L
  exact ⟨ℋ, h1, h2, h3, σ, b, S, hS_ne, hb_coc, hb_lb⟩

end NonvanishingCocycleAmenable

end Group.BurgerMozes
