module

public import PaperLib.Probability.RoughPath.PVariation.Control
public import PaperLib.Probability.RoughPath.Sewing
public import PaperLib.Probability.RoughPath.ShuffleAlgebra
public import PaperLib.Probability.SingularSPDE.RoughCoarsening

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Levelwise Rough-Path Controls and Inductive Sewing Core for Lyons's Extension

In Lean with standard axioms, the levelwise $p$-variation control `roughControl` on $[a, b]$
(and its joint continuity on geometric $p$-rough paths via uniform $p$-variation approximation),
together with the inductive sewing construction `roughSignatureLevelLeAux` and its Chen
multiplicativity and control-dominance properties.

## Main declarations

- `ProbabilityTheory.roughControl`, `ProbabilityTheory.isControlOn_roughControl`,
  `ProbabilityTheory.continuousOn_roughControl_geometric`,
  `ProbabilityTheory.norm_pRoughPath_le_roughControl`: levelwise $p$-variation control on $[a, b]$
  for $p$-rough paths and joint continuity on $[a, b] \times [a, b]$ for geometric $p$-rough paths.
- `ProbabilityTheory.lyonsNextGerm`, `ProbabilityTheory.roughSignatureLevelLeAux`,
  `ProbabilityTheory.roughSignatureLevelLeAux_base`,
  `ProbabilityTheory.roughSignatureLevelLeAux_succ`,
  `ProbabilityTheory.roughSignatureLevelLeAux_cohere`,
  `ProbabilityTheory.roughSignatureLevelLeAux_zero`,
  `ProbabilityTheory.lyons_germCoboundary_eq`, `ProbabilityTheory.chen_all_of_ordered`:
  inductive Gubinelli-sewing construction of full formal tensor signatures above
  $\lfloor p \rfloor$, coboundary identity, and ordered-to-full Chen lifting.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Levelwise $p$-variation controls and continuous controls for geometric rough paths -/

section GeometricControlHelpers

/-- Canonical extended two-parameter map on $\mathbb{R} \times \mathbb{R}$ associated to level $k$
of a $p$-rough path on $[a, b]$. -/
noncomputable def pRoughPathExt {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) (k : ℕ) (u v : ℝ) : (Fin k → Fin d) → ℝ :=
  if hk : k < ⌊p⌋₊ + 1 then
    if hu : u ∈ Set.Icc a b then if hv : v ∈ Set.Icc a b then
      X.toFun ⟨u, hu⟩ ⟨v, hv⟩ ⟨k, hk⟩ else 0 else 0
  else 0

@[simp, grind =] lemma pRoughPathExt_mem {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) {k : ℕ} (hk : k < ⌊p⌋₊ + 1) {u v : ℝ} (hu : u ∈ Set.Icc a b)
    (hv : v ∈ Set.Icc a b) : pRoughPathExt X k u v = X.toFun ⟨u, hu⟩ ⟨v, hv⟩ ⟨k, hk⟩ := by
  simp [pRoughPathExt, hk, hu, hv]

private lemma twoParamEPVar_eq_ePVarOn {E : Type*} [SeminormedAddCommGroup E] {q : ℝ}
    (hq : 0 < q) (R : ℝ × ℝ → E) (s t : ℝ) :
    RoughPath.twoParamEPVar q R s t = (ePVarOn q (fun u v ↦ R (u, v)) s t) ^ q := by
  rw [RoughPath.twoParamEPVar_def, ePVarOn_def, ENNReal.rpow_inv_rpow hq.ne']
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨m, u, hu, hmem⟩ ↦ ?_
    let u' : Fin (m + 1) → ℝ := fun i ↦ u i.1
    have hu' : Monotone u' := fun i j hij ↦ hu (Set.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt))
      (Set.mem_Iic.mpr (Nat.le_of_lt_succ j.isLt)) hij
    have hmem' : ∀ i, u' i ∈ Set.Icc s t := fun i ↦ hmem i.1 (Nat.le_of_lt_succ i.isLt)
    have hsum : ∑ i ∈ Finset.range m, ‖R (u i, u (i + 1))‖ₑ ^ q =
        ∑ i : Fin m, (‖R (u' i.castSucc, u' i.succ)‖ₑ) ^ q :=
      (Fin.sum_univ_eq_sum_range _ m).symm
    rw [hsum]
    exact le_iSup_of_le m (le_iSup_of_le u' (le_iSup_of_le hu' (le_iSup_of_le hmem' le_rfl)))
  · refine iSup_le fun m ↦ iSup_le fun u ↦ iSup_le fun hu ↦ iSup_le fun hmem ↦ ?_
    let v : ℕ → ℝ := fun i ↦ if hi : i ≤ m then u ⟨i, by omega⟩ else u (Fin.last m)
    have hv : MonotoneOn v (Set.Iic m) := fun i hi j hj hij ↦ by
      simp only [Set.mem_Iic] at hi hj; simp only [v, hi, hj, ↓reduceDIte]
      exact hu (Fin.mk_le_mk.mpr hij)
    have hvmem : ∀ i ≤ m, v i ∈ Set.Icc s t := fun i hi ↦ by
      simp only [v, hi, ↓reduceDIte]; exact hmem _
    have hsum : ∑ i : Fin m, (‖R (u i.castSucc, u i.succ)‖ₑ) ^ q =
        ∑ i ∈ Finset.range m, ‖R (v i, v (i + 1))‖ₑ ^ q := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : i.1 ≤ m := i.isLt.le; have h2 : i.1 + 1 ≤ m := i.isLt
      simp only [v, h1, h2, ↓reduceDIte]; rfl
    rw [hsum]; exact RoughPath.sum_enorm_rpow_le_twoParamEPVar hv hvmem

/-- Levelwise $p$-variation control on $[a, b]$ of a `PRoughPath`. -/
noncomputable def roughControl {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) (st : ℝ × ℝ) : ℝ≥0 :=
  if st.1 ≤ st.2 then
    ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
      Real.toNNReal (pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) st.1 st.2 ^ (p / (k.1 : ℝ)))
  else 0

lemma roughControl_of_le {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) {s t : ℝ} (hst : s ≤ t) :
    (roughControl X (s, t) : ℝ) =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) s t ^ (p / (k.1 : ℝ)) := by
  simp only [roughControl, hst, ↓reduceIte, NNReal.coe_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Real.coe_toNNReal _ (Real.rpow_nonneg (pVarOn_nonneg ..) _)

private lemma ePVarOn_pRoughPathExt_ne_top {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) {k : Fin (⌊p⌋₊ + 1)} (hk : 1 ≤ k.1) :
    ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) a b ≠ ⊤ := by
  rw [ePVarOn_eq_ePVar]
  have heq : (fun u v : Set.Icc a b ↦ pRoughPathExt X k.1 u.1 v.1) =
      fun u v ↦ X.toFun u v k := by funext u v; exact pRoughPathExt_mem X k.2 u.2 v.2
  rw [heq]; exact (X.hasFinitePVar.2 k hk).ne

theorem isControlOn_roughControl {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) : RoughPath.IsControlOn (roughControl X) (Set.Icc a b) := by
  refine ⟨fun t ht ↦ ?_, fun s u t hs hu ht hsu hut ↦ ?_⟩
  · simp only [roughControl, le_rfl, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk1)
    have hdiag : pRoughPathExt X k.1 t t = 0 := by
      rw [pRoughPathExt_mem X k.2 ht ht, X.hasFinitePVar.1.diag_eq_tensorOne ⟨t, ht⟩]
      exact funext fun _ ↦ tensorOne_of_ne_zero (by have := hk1; exact Nat.pos_iff_ne_zero.mp hk1) _
    rw [pVarOn_self hq hdiag, Real.zero_rpow hq.ne', Real.toNNReal_zero]
  · rw [← NNReal.coe_le_coe, NNReal.coe_add, roughControl_of_le X hsu,
      roughControl_of_le X hut, roughControl_of_le X (hsu.trans hut), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk1)
    have hfin : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) s t ≠ ⊤ :=
      ne_top_of_le_ne_top (ePVarOn_pRoughPathExt_ne_top X hk1) (ePVarOn_mono_Icc hq _ hs.1 ht.2)
    exact pVarOn_rpow_add_le hq hfin hsu hut

theorem pVarOn_sub_le_dist_pRoughPath {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X Y : PRoughPath d hp a b) {k : Fin (⌊p⌋₊ + 1)} (hk : 1 ≤ k.1)
    {s t : ℝ} (has : a ≤ s) (htb : t ≤ b) :
    pVarOn (p / (k.1 : ℝ)) (fun u v ↦ pRoughPathExt X k.1 u v - pRoughPathExt Y k.1 u v) s t ≤
      dist X Y := by
  have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk)
  have h1 : ePVarOn (p / (k.1 : ℝ)) (fun u v ↦ pRoughPathExt X k.1 u v - pRoughPathExt Y k.1 u v)
      s t ≤ ePVar (p / (k.1 : ℝ)) (fun u v ↦ X.toFun u v k - Y.toFun u v k) := by
    refine (ePVarOn_mono_Icc hq _ has htb).trans_eq ?_
    rw [ePVarOn_eq_ePVar]; congr 1; funext u v
    rw [pRoughPathExt_mem X k.2 u.2 v.2, pRoughPathExt_mem Y k.2 u.2 v.2]
  have h2 : ePVar (p / (k.1 : ℝ)) (fun u v ↦ X.toFun u v k - Y.toFun u v k) ≤
      ePVarDist p X.toFun Y.toFun := by
    rw [ePVarDist_def]
    exact Finset.single_le_sum (f := fun j : Fin (⌊p⌋₊ + 1) ↦
      ePVar (p / (j.1 : ℝ)) (fun u v ↦ X.toFun u v j - Y.toFun u v j))
      (fun _ _ ↦ bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  rw [pVarOn_def, dist_pRoughPath_eq]
  exact ENNReal.toReal_mono (ePVarDist_lt_top hp X.hasFinitePVar Y.hasFinitePVar).ne (h1.trans h2)

theorem norm_pRoughPath_le_roughControl {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) {k : Fin (⌊p⌋₊ + 1)} (hk : 1 ≤ k.1)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ‖X.toFun ⟨s, has, hst.trans htb⟩ ⟨t, has.trans hst, htb⟩ k‖ ≤
      (roughControl X (s, t) : ℝ) ^ ((k.1 : ℝ) / p) := by
  have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans_le hp
  have hq : 0 < p / (k.1 : ℝ) := div_pos hp_pos hk_pos
  have hfin : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) s t ≠ ⊤ :=
    ne_top_of_le_ne_top (ePVarOn_pRoughPathExt_ne_top X hk) (ePVarOn_mono_Icc hq _ has htb)
  have h1 : ‖X.toFun ⟨s, has, hst.trans htb⟩ ⟨t, has.trans hst, htb⟩ k‖ ≤
      pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) s t := by
    have hle := norm_le_pVarOn hq hfin le_rfl hst le_rfl
    rwa [pRoughPathExt_mem X k.2 ⟨has, hst.trans htb⟩ ⟨has.trans hst, htb⟩] at hle
  have h2 : pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) s t ^ (p / (k.1 : ℝ)) ≤
      (roughControl X (s, t) : ℝ) := by
    rw [roughControl_of_le X hst]
    exact Finset.single_le_sum (f := fun j : Fin (⌊p⌋₊ + 1) ↦
        pVarOn (p / (j.1 : ℝ)) (pRoughPathExt X j.1) s t ^ (p / (j.1 : ℝ)))
      (fun _ _ ↦ Real.rpow_nonneg (pVarOn_nonneg ..) _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (pVarOn_nonneg ..) _) h2
    (div_nonneg hk_pos.le hp_pos.le)
  rw [← Real.rpow_mul (pVarOn_nonneg ..)] at hrpow
  have hexp : p / (k.1 : ℝ) * ((k.1 : ℝ) / p) = 1 := by field_simp [hp_pos.ne', hk_pos.ne']
  rw [hexp, Real.rpow_one] at hrpow
  exact h1.trans hrpow

private lemma continuousOn_smooth_pVarOn_rpow {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    {z : ℝ → Fin d → ℝ} (hz : ContDiff ℝ 1 z) {k : Fin (⌊p⌋₊ + 1)} (hk : 1 ≤ k.1) :
    ContinuousOn (fun st : ℝ × ℝ ↦
        if st.1 ≤ st.2 then
          pVarOn (p / (k.1 : ℝ)) (pRoughPathExt (smoothPRoughPath hp a b z hz) k.1) st.1 st.2 ^
            (p / (k.1 : ℝ))
        else 0)
      (Set.Icc a b ×ˢ Set.Icc a b) := by
  have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk)
  let R : ℝ × ℝ → ((Fin k.1 → Fin d) → ℝ) := fun xy ↦ smoothSignature ⌊p⌋₊ z xy.1 xy.2 k
  have hcontR : ContinuousOn R (Set.Icc a b ×ˢ Set.Icc a b) := by
    have hsingle : ∀ w : Fin k.1 → Fin d,
        Continuous (fun xy : ℝ × ℝ ↦ smoothSignatureLevel z k.1 xy.1 xy.2 w) := fun w ↦ by
      have hchen : ∀ s t : ℝ, smoothSignatureLevel z k.1 s t w =
          fullTensorMul (fullTensorInv (smoothFullSignature z a s))
            (smoothFullSignature z a t) k.1 w := fun s t ↦ by
        have hinv : fullTensorMul (fullTensorInv (smoothFullSignature z a s))
            (smoothFullSignature z a s) = fullTensorOne d :=
          fullTensorInv_fullTensorMul fun _ ↦ rfl
        have hmul := congrArg (fullTensorMul (fullTensorInv (smoothFullSignature z a s)))
          (smoothFullSignature_chen hz a s t)
        rw [← fullTensorMul_assoc, hinv, fullTensorOne_mul] at hmul
        exact congrFun (congrFun hmul k.1) w
      simp_rw [hchen]
      have hinv_cont : ∀ m (v : Fin m → Fin d),
          Continuous (fun s ↦ fullTensorInv (smoothFullSignature z a s) m v) := fun m ↦ by
        induction m using Nat.strong_induction_on with
        | ind m ih =>
          intro v; cases m with
          | zero => simp_rw [fullTensorInv_zero]; exact continuous_const
          | succ m =>
            have hdef : (fun s ↦ fullTensorInv (smoothFullSignature z a s) (m + 1) v) =
                fun s ↦ -∑ j : Fin (m + 1),
                  smoothSignatureLevel z (j.1 + 1) a s (fun i ↦ v ⟨i.1, by omega⟩) *
                    fullTensorInv (smoothFullSignature z a s) (m - j.1)
                      (fun i ↦ v ⟨j.1 + 1 + i.1, by omega⟩) :=
              funext fun s ↦ by rw [fullTensorInv_succ]; simp only [smoothFullSignature_apply]
            rw [hdef]
            exact (continuous_finsetSum Finset.univ fun j _ ↦
              (continuous_smoothSignatureLevel hz (j.1 + 1) a _).mul
                (ih (m - j.1) (by omega) _)).neg
      simp only [fullTensorMul_apply]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        ((hinv_cont j.1 _).comp continuous_fst).mul
          ((continuous_smoothSignatureLevel hz (k.1 - j.1) a _).comp continuous_snd)
    exact (continuous_pi fun w ↦ hsingle w).continuousOn
  have hdiag : ∀ t ∈ Set.Icc a b, R (t, t) = 0 := fun t _ ↦ by
    funext w; change smoothSignatureLevel z k.1 t t w = 0
    have hk_eq : k.1 = (k.1 - 1) + 1 := by omega
    generalize_proofs; revert w; rw [hk_eq]; intro w; exact smoothSignatureLevel_self_succ z _ t w
  have hR : RoughPath.HasFiniteTwoParamPVar (p / (k.1 : ℝ)) R a b := by
    rw [RoughPath.hasFiniteTwoParamPVar_iff, twoParamEPVar_eq_ePVarOn hq]
    have hfin : ePVarOn (p / (k.1 : ℝ)) (fun u v ↦ R (u, v)) a b ≠ ⊤ := by
      rw [ePVarOn_eq_ePVar]; exact ((smoothPRoughPath hp a b z hz).hasFinitePVar.2 k hk).ne
    exact ENNReal.rpow_ne_top_of_nonneg hq.le hfin
  have hcont_ctrl := RoughPath.continuousOn_twoParamPVarControl hq hcontR hdiag hR
  refine (NNReal.continuous_coe.comp_continuousOn hcont_ctrl).congr fun ⟨s, t⟩ ⟨hs, ht⟩ ↦ ?_
  dsimp only [Function.comp_apply]
  split_ifs with hst
  · rw [RoughPath.twoParamPVarControl_of_le _ _ hst, RoughPath.twoParamPVar_rpow hq,
      twoParamEPVar_eq_ePVarOn hq]
    have heq_on : ePVarOn (p / (k.1 : ℝ))
          (pRoughPathExt (smoothPRoughPath hp a b z hz) k.1) s t =
        ePVarOn (p / (k.1 : ℝ)) (fun u v ↦ R (u, v)) s t := by
      rw [ePVarOn_def, ePVarOn_def]
      congr 1; refine iSup_congr fun m ↦ iSup_congr fun u ↦ iSup_congr fun _ ↦
        iSup_congr fun hm ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hmem1 : u i.castSucc ∈ Set.Icc a b := ⟨hs.1.trans (hm _).1, (hm _).2.trans ht.2⟩
      have hmem2 : u i.succ ∈ Set.Icc a b := ⟨hs.1.trans (hm _).1, (hm _).2.trans ht.2⟩
      rw [pRoughPathExt_mem _ k.2 hmem1 hmem2]; rfl
    rw [pVarOn_def, ENNReal.toReal_rpow, heq_on]
  · rw [RoughPath.twoParamPVarControl_of_gt _ _ (not_le.mp hst), NNReal.coe_zero]

private lemma continuousOn_finsetSum_nnreal {ι α : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ≥0} {t : Set α} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun a ↦ ∑ i ∈ s, f i a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousOn_const
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have heq : (fun a ↦ ∑ j ∈ insert i s, f j a) = fun a ↦ f i a + ∑ j ∈ s, f j a :=
      funext fun a ↦ Finset.sum_insert hi
    rw [heq]; exact h1.add h2

theorem continuousOn_roughControl_geometric {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X : GeometricPRoughPath d hp a b) :
    ContinuousOn (roughControl X.1) (Set.Icc a b ×ˢ Set.Icc a b) := by
  obtain ⟨Z, hZ_mem, hZ_tend⟩ := mem_closure_iff_seq_limit.mp X.2
  choose zn hzn hZ_eq using hZ_mem
  have hterm_cont : ∀ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
      ContinuousOn (fun st : ℝ × ℝ ↦
        Real.toNNReal (if st.1 ≤ st.2 then
          pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) st.1 st.2 ^ (p / (k.1 : ℝ))
        else 0)) (Set.Icc a b ×ˢ Set.Icc a b) := by
    intro k hk
    have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk1)
    have hq1 : 1 ≤ p / (k.1 : ℝ) := one_le_div_of_le_floor hp hk1
    let fn : ℕ → ℝ × ℝ → ℝ := fun n st ↦
      if st.1 ≤ st.2 then
        pVarOn (p / (k.1 : ℝ)) (pRoughPathExt (Z n) k.1) st.1 st.2 ^ (p / (k.1 : ℝ))
      else 0
    let f : ℝ × ℝ → ℝ := fun st ↦
      if st.1 ≤ st.2 then
        pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) st.1 st.2 ^ (p / (k.1 : ℝ))
      else 0
    have hfn_cont : ∀ n, ContinuousOn (fn n) (Set.Icc a b ×ˢ Set.Icc a b) := fun n ↦ by
      have heq : fn n = fun st : ℝ × ℝ ↦
          if st.1 ≤ st.2 then
            pVarOn (p / (k.1 : ℝ)) (pRoughPathExt (smoothPRoughPath hp a b (zn n) (hzn n)) k.1)
              st.1 st.2 ^ (p / (k.1 : ℝ))
          else 0 := by funext st; simp only [fn, hZ_eq n]
      rw [heq]; exact continuousOn_smooth_pVarOn_rpow hp (hzn n) hk1
    have hf_unif : TendstoUniformlyOn fn f atTop (Set.Icc a b ×ˢ Set.Icc a b) := by
      have hX_fin : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) a b ≠ ⊤ :=
        ePVarOn_pRoughPathExt_ne_top X.1 hk1
      set M : ℝ := pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) a b + 1
      have huc : UniformContinuousOn (fun r : ℝ ↦ r ^ (p / (k.1 : ℝ))) (Set.Icc 0 M) :=
        isCompact_Icc.uniformContinuousOn_of_continuous
          (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le)
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hZ_tend (min δ 1) (lt_min hδ zero_lt_one)
      refine eventually_atTop.mpr ⟨N₀, fun n hn ⟨s, t⟩ ⟨hs, ht⟩ ↦ ?_⟩
      dsimp only [fn, f]
      split_ifs with hst
      · have hdist_n : dist (Z n) X.1 < min δ 1 := hN₀ n hn
        have hfin_Xst : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) s t ≠ ⊤ :=
          ne_top_of_le_ne_top hX_fin (ePVarOn_mono_Icc hq _ hs.1 ht.2)
        have hfin_Znst : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt (Z n) k.1) s t ≠ ⊤ :=
          ne_top_of_le_ne_top (ePVarOn_pRoughPathExt_ne_top (Z n) hk1)
            (ePVarOn_mono_Icc hq _ hs.1 ht.2)
        have hdiff_fin : ePVarOn (p / (k.1 : ℝ))
            (fun u v ↦ pRoughPathExt (Z n) k.1 u v - pRoughPathExt X.1 k.1 u v) s t ≠ ⊤ := by
          refine ne_top_of_le_ne_top ?_
            (ePVarOn_add_le hq1 (pRoughPathExt (Z n) k.1) (fun u v ↦ -pRoughPathExt X.1 k.1 u v)
              s t)
          rw [ePVarOn_neg]; exact ENNReal.add_ne_top.mpr ⟨hfin_Znst, hfin_Xst⟩
        have hsub1 : pVarOn (p / (k.1 : ℝ)) (pRoughPathExt (Z n) k.1) s t -
            pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) s t ≤ dist (Z n) X.1 := by
          have htri := pVarOn_add_le hq1 hfin_Xst hdiff_fin
          have hsum_eq : (fun u v ↦ pRoughPathExt X.1 k.1 u v +
              (pRoughPathExt (Z n) k.1 u v - pRoughPathExt X.1 k.1 u v)) =
              pRoughPathExt (Z n) k.1 := by funext u v; ring
          rw [hsum_eq] at htri
          linarith [pVarOn_sub_le_dist_pRoughPath hp (Z n) X.1 hk1 hs.1 ht.2]
        have hsub2 : pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) s t -
            pVarOn (p / (k.1 : ℝ)) (pRoughPathExt (Z n) k.1) s t ≤ dist (Z n) X.1 := by
          have hdiff_fin' : ePVarOn (p / (k.1 : ℝ))
              (fun u v ↦ pRoughPathExt X.1 k.1 u v - pRoughPathExt (Z n) k.1 u v) s t ≠ ⊤ := by
            have heq : (fun u v ↦ pRoughPathExt X.1 k.1 u v - pRoughPathExt (Z n) k.1 u v) =
                fun u v ↦ -(pRoughPathExt (Z n) k.1 u v - pRoughPathExt X.1 k.1 u v) := by
              funext u v; ring
            rw [heq, ePVarOn_neg]; exact hdiff_fin
          have htri := pVarOn_add_le hq1 hfin_Znst hdiff_fin'
          have hsum_eq : (fun u v ↦ pRoughPathExt (Z n) k.1 u v +
              (pRoughPathExt X.1 k.1 u v - pRoughPathExt (Z n) k.1 u v)) =
              pRoughPathExt X.1 k.1 := by funext u v; ring
          rw [hsum_eq] at htri
          have hrev := pVarOn_sub_le_dist_pRoughPath hp X.1 (Z n) hk1 hs.1 ht.2
          rw [dist_comm] at hrev; linarith
        have hX_mem : pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) s t ∈ Set.Icc 0 M :=
          ⟨pVarOn_nonneg .., (pVarOn_mono_Icc hq hX_fin hs.1 ht.2).trans (by linarith)⟩
        have hZn_mem : pVarOn (p / (k.1 : ℝ)) (pRoughPathExt (Z n) k.1) s t ∈ Set.Icc 0 M :=
          ⟨pVarOn_nonneg .., by
            have := pVarOn_mono_Icc hq hX_fin hs.1 ht.2
            linarith [hdist_n.trans_le (min_le_right δ 1)]⟩
        have hdist_r : dist (pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) s t)
            (pVarOn (p / (k.1 : ℝ)) (pRoughPathExt (Z n) k.1) s t) < δ := by
          rw [Real.dist_eq, abs_lt]
          have hd_lt : dist (Z n) X.1 < δ := hdist_n.trans_le (min_le_left δ 1)
          constructor <;> linarith
        exact hδ_unif _ hX_mem _ hZn_mem hdist_r
      · simp [hε]
    exact continuous_real_toNNReal.comp_continuousOn
      (hf_unif.continuousOn (Frequently.of_forall hfn_cont))
  have heq : Set.EqOn (roughControl X.1)
      (fun st : ℝ × ℝ ↦ ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        Real.toNNReal (if st.1 ≤ st.2 then
          pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X.1 k.1) st.1 st.2 ^ (p / (k.1 : ℝ))
        else 0))
      (Set.Icc a b ×ˢ Set.Icc a b) := fun ⟨s, t⟩ _ ↦ by
    dsimp only [roughControl]; split_ifs with hst <;> simp
  exact (continuousOn_finsetSum_nnreal _ hterm_cont).congr heq

end GeometricControlHelpers

section LyonsSewingCore

/-- Canonical forward sewing germ $\Xi(u, v)$ at level $M_0 + 1$. -/
noncomputable def lyonsNextGerm {d : ℕ} (prev : ℝ → ℝ → FullTensor d) (a : ℝ) (M0 : ℕ)
    (uv : ℝ × ℝ) (w : Fin (M0 + 1) → Fin d) : ℝ :=
  ∑ j : Fin M0,
    prev a uv.1 (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
      prev uv.1 uv.2 (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)

/-- Inductive level-$M$ Chen-multiplicative extension of a $p$-rough path $X$ constructed via
Gubinelli's sewing lemma (`RoughPath.sewingMap`) at each level $M > \lfloor p \rfloor$. -/
noncomputable def roughSignatureLevelLeAux {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) : (M : ℕ) → ℝ → ℝ → FullTensor d
  | M, s, t =>
    if hle : M ≤ ⌊p⌋₊ then
      fun k w ↦
        if hk : k ≤ M then
          if hs : s ∈ Set.Icc a b then if ht : t ∈ Set.Icc a b then
            X.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, by omega⟩ w else 0 else 0
        else 0
    else
      let M0 := M - 1
      let prev := roughSignatureLevelLeAux X M0
      let Ξ : ℝ × ℝ → ((Fin (M0 + 1) → Fin d) → ℝ) := lyonsNextGerm prev a M0
      let fwd : ℝ → ℝ → FullTensor d := fun u v k ξ ↦
        if k ≤ M0 then prev u v k ξ
        else if hk1 : k = M0 + 1 then
          RoughPath.sewingMap Ξ (u, v) (fun i ↦ ξ ⟨i.1, hk1 ▸ i.2⟩) -
            Ξ (u, v) (fun i ↦ ξ ⟨i.1, hk1 ▸ i.2⟩)
        else 0
      let next : ℝ → ℝ → (Fin (M0 + 1) → Fin d) → ℝ := fun u v w ↦
        if u ≤ v then RoughPath.sewingMap Ξ (u, v) w - Ξ (u, v) w
        else fullTensorInv (fwd v u) (M0 + 1) w
      fun k w ↦
        if k ≤ M0 then prev s t k w
        else if hk1 : k = M0 + 1 then next s t (hk1 ▸ w)
        else 0
termination_by M _ _ => M

lemma roughSignatureLevelLeAux_base {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) {M : ℕ} (hle : M ≤ ⌊p⌋₊) (s t : ℝ) (k : ℕ) (w : Fin k → Fin d) :
    roughSignatureLevelLeAux X M s t k w =
      if hk : k ≤ M then
        if hs : s ∈ Set.Icc a b then if ht : t ∈ Set.Icc a b then
          X.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, by omega⟩ w else 0 else 0
      else 0 := by
  rw [roughSignatureLevelLeAux, dite_eq_left hle]

lemma roughSignatureLevelLeAux_succ {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) {M0 : ℕ} (hle : ⌊p⌋₊ ≤ M0) (s t : ℝ) :
    roughSignatureLevelLeAux X (M0 + 1) s t =
      let prev := roughSignatureLevelLeAux X M0
      let Ξ : ℝ × ℝ → ((Fin (M0 + 1) → Fin d) → ℝ) := lyonsNextGerm prev a M0
      let fwd : ℝ → ℝ → FullTensor d := fun u v k ξ ↦
        if k ≤ M0 then prev u v k ξ
        else if hk1 : k = M0 + 1 then
          RoughPath.sewingMap Ξ (u, v) (fun i ↦ ξ ⟨i.1, hk1 ▸ i.2⟩) -
            Ξ (u, v) (fun i ↦ ξ ⟨i.1, hk1 ▸ i.2⟩)
        else 0
      let next : ℝ → ℝ → (Fin (M0 + 1) → Fin d) → ℝ := fun u v w ↦
        if u ≤ v then RoughPath.sewingMap Ξ (u, v) w - Ξ (u, v) w
        else fullTensorInv (fwd v u) (M0 + 1) w
      fun k w ↦
        if k ≤ M0 then prev s t k w
        else if hk1 : k = M0 + 1 then next s t (hk1 ▸ w)
        else 0 := by
  rw [roughSignatureLevelLeAux, dite_eq_right (show ¬ (M0 + 1 ≤ ⌊p⌋₊) by omega)]
  rfl

lemma roughSignatureLevelLeAux_cohere {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) :
    ∀ (M : ℕ) (s t : ℝ) {k : ℕ}, k ≤ M → (w : Fin k → Fin d) →
      roughSignatureLevelLeAux X M s t k w = roughSignatureLevelLeAux X k s t k w
  | M, s, t, k, hk, w => by
    by_cases hM : M ≤ ⌊p⌋₊
    · rw [roughSignatureLevelLeAux_base X hM, roughSignatureLevelLeAux_base X (hk.trans hM)]
      simp only [hk, le_rfl, ↓reduceDIte]
    · obtain ⟨M0, rfl⟩ : ∃ M0, M = M0 + 1 := ⟨M - 1, by omega⟩
      have hM0 : ⌊p⌋₊ ≤ M0 := by omega
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rfl
      · have hle0 : k ≤ M0 := Nat.lt_succ_iff.mp hlt
        rw [roughSignatureLevelLeAux_succ X hM0]; dsimp only
        rw [ite_eq_left hle0]
        exact roughSignatureLevelLeAux_cohere X M0 s t hle0 w

lemma roughSignatureLevelLeAux_zero {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X : PRoughPath d hp a b) (M : ℕ) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (w : Fin 0 → Fin d) : roughSignatureLevelLeAux X M s t 0 w = 1 := by
  rw [roughSignatureLevelLeAux_cohere X M s t (Nat.zero_le M) w,
    roughSignatureLevelLeAux_base X (Nat.zero_le _)]
  simp only [le_rfl, hs, ht, ↓reduceDIte]
  exact congrFun (X.hasFinitePVar.1.1 ⟨s, hs⟩ ⟨t, ht⟩) w

lemma lyons_germCoboundary_eq {d : ℕ} {a b : ℝ} (prev : ℝ → ℝ → FullTensor d) (M0 : ℕ)
    (h0 : ∀ {s t : ℝ}, s ∈ Set.Icc a b → t ∈ Set.Icc a b → ∀ w : Fin 0 → Fin d, prev s t 0 w = 1)
    (hchen : ∀ (s u t : ℝ), s ∈ Set.Icc a b → u ∈ Set.Icc a b → t ∈ Set.Icc a b →
      ∀ k ≤ M0, ∀ w : Fin k → Fin d,
        fullTensorMul (prev s u) (prev u t) k w = prev s t k w)
    {s u t : ℝ} (hs : s ∈ Set.Icc a b) (hu : u ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (w : Fin (M0 + 1) → Fin d) :
    RoughPath.germCoboundary (lyonsNextGerm prev a M0) (s, u, t) w =
      -∑ j : Fin M0,
        prev s u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
          prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) := by
  have ha : a ∈ Set.Icc a b := ⟨le_rfl, hs.1.trans hs.2⟩
  rw [RoughPath.germCoboundary_apply]
  change (lyonsNextGerm prev a M0 (s, t) w - lyonsNextGerm prev a M0 (s, u) w -
    lyonsNextGerm prev a M0 (u, t) w) = _
  have hexp1 : ∀ (j : Fin M0),
      prev a u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) =
        prev s u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) +
        ∑ r : Fin (j.1 + 1),
          prev a s (r.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
            prev s u (j.1 - r.1) (fun i ↦ w ⟨r.1 + 1 + i.1, by omega⟩) := fun j ↦ by
    have hc := (hchen a s u ha hs hu (j.1 + 1) (by omega) (fun i ↦ w ⟨i.1, by omega⟩)).symm
    rw [fullTensorMul_apply, Fin.sum_univ_succ] at hc
    have h0' : prev a s 0 (fun i : Fin 0 ↦ w ⟨i.1, by omega⟩) = 1 := h0 ha hs _
    have h0_term : (prev a s (0 : Fin (j.1 + 2)).1 (fun i ↦ w ⟨i.1, by omega⟩) *
        prev s u (j.1 + 1 - (0 : Fin (j.1 + 2)).1)
          (fun i ↦ w ⟨(0 : Fin (j.1 + 2)).1 + i.1, by omega⟩)) =
        prev s u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) := by
      simp only [Fin.val_zero, Nat.sub_zero, zero_add]; rw [h0', one_mul]
    rw [h0_term] at hc
    refine hc.trans (congrArg _ (Finset.sum_congr rfl fun r _ ↦ ?_))
    have hcast : ∀ {a₁ a₂ : ℕ} (ha1 : a₁ = a₂) (g₁ : Fin a₁ → Fin d) (g₂ : Fin a₂ → Fin d),
        (∀ i : Fin a₁, g₁ i = g₂ ⟨i.1, ha1 ▸ i.2⟩) → prev s u a₁ g₁ = prev s u a₂ g₂ := by
      rintro a₁ _ rfl g₁ g₂ h; congr 1; exact funext h
    simp only [Fin.val_succ]
    refine congrArg₂ (· * ·) rfl ?_
    exact hcast (by omega) _ _ fun i ↦ congrArg w (Fin.ext rfl)
  have hexp2 : ∀ (j : Fin M0),
      prev s t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) -
          prev s u (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) =
        ∑ r : Fin (M0 - j.1),
          prev s u r.1 (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) *
            prev u t (M0 - j.1 - r.1) (fun i ↦ w ⟨j.1 + 1 + r.1 + i.1, by omega⟩) := fun j ↦ by
    have hc := (hchen s u t hs hu ht (M0 - j.1) (by omega)
      (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)).symm
    rw [fullTensorMul_apply, Fin.sum_univ_castSucc] at hc
    have hlast : prev u t (M0 - j.1 - (Fin.last (M0 - j.1)).1)
        (fun i ↦ w ⟨j.1 + 1 + ((Fin.last (M0 - j.1)).1 + i.1), by omega⟩) = 1 := by
      have hcast : ∀ {a₁ : ℕ} (ha1 : a₁ = 0) (g : Fin a₁ → Fin d), prev u t a₁ g = 1 := by
        rintro _ rfl g; exact h0 hu ht g
      exact hcast (by simp) _
    have hlast_eq : (prev s u (Fin.last (M0 - j.1)).1 (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) *
        prev u t (M0 - j.1 - (Fin.last (M0 - j.1)).1)
          (fun i ↦ w ⟨j.1 + 1 + ((Fin.last (M0 - j.1)).1 + i.1), by omega⟩)) =
        prev s u (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) := by
      rw [hlast, mul_one]; rfl
    rw [hlast_eq] at hc
    rw [hc, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun r _ ↦ by
      simp only [Fin.val_castSucc]; congr 2; funext i; congr 1; exact Fin.ext (by dsimp; omega)
  have hLHS : lyonsNextGerm prev a M0 (s, t) w - lyonsNextGerm prev a M0 (s, u) w =
      ∑ j : Fin M0, ∑ r : Fin (M0 - j.1),
        prev a s (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
          (prev s u r.1 (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) *
            prev u t (M0 - j.1 - r.1) (fun i ↦ w ⟨j.1 + 1 + r.1 + i.1, by omega⟩)) := by
    simp only [lyonsNextGerm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← mul_sub, hexp2 j, Finset.mul_sum]
  have hRHS : lyonsNextGerm prev a M0 (u, t) w =
      (∑ j : Fin M0,
        prev s u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
          prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)) +
      ∑ j : Fin M0, ∑ r : Fin (j.1 + 1),
        (prev a s (r.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
          prev s u (j.1 - r.1) (fun i ↦ w ⟨r.1 + 1 + i.1, by omega⟩)) *
          prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) := by
    simp only [lyonsNextGerm]
    calc ∑ j : Fin M0, prev a u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
          prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)
        = ∑ j : Fin M0, (prev s u (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
            prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) +
            (∑ r : Fin (j.1 + 1), prev a s (r.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
              prev s u (j.1 - r.1) (fun i ↦ w ⟨r.1 + 1 + i.1, by omega⟩)) *
              prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [hexp1 j, add_mul]
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_mul]
  have hdouble :
      ∑ j : Fin M0, ∑ r : Fin (M0 - j.1),
        prev a s (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
          (prev s u r.1 (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) *
            prev u t (M0 - j.1 - r.1) (fun i ↦ w ⟨j.1 + 1 + r.1 + i.1, by omega⟩)) =
      ∑ j : Fin M0, ∑ r : Fin (j.1 + 1),
        (prev a s (r.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
          prev s u (j.1 - r.1) (fun i ↦ w ⟨r.1 + 1 + i.1, by omega⟩)) *
          prev u t (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) := by
    let fL : (Σ j : Fin M0, Fin (M0 - j.1)) → ℝ := fun q ↦
      prev a s (q.1.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
        (prev s u q.2.1 (fun i ↦ w ⟨q.1.1 + 1 + i.1, by omega⟩) *
          prev u t (M0 - q.1.1 - q.2.1) (fun i ↦ w ⟨q.1.1 + 1 + q.2.1 + i.1, by omega⟩))
    let fR : (Σ j : Fin M0, Fin (j.1 + 1)) → ℝ := fun p ↦
      (prev a s (p.2.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
        prev s u (p.1.1 - p.2.1) (fun i ↦ w ⟨p.2.1 + 1 + i.1, by omega⟩)) *
        prev u t (M0 - p.1.1) (fun i ↦ w ⟨p.1.1 + 1 + i.1, by omega⟩)
    let e : (Σ j : Fin M0, Fin (M0 - j.1)) ≃ (Σ j : Fin M0, Fin (j.1 + 1)) :=
      { toFun := fun ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ ↦ ⟨⟨j + r, by dsimp at hr; omega⟩, ⟨j, by dsimp; omega⟩⟩
        invFun := fun ⟨⟨j', hj'⟩, ⟨r', hr'⟩⟩ ↦
          ⟨⟨r', by dsimp at hr'; omega⟩, ⟨j' - r', by dsimp at hr' ⊢; omega⟩⟩
        left_inv := fun ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ ↦ by
          dsimp at hr ⊢
          refine Sigma.ext (Fin.ext rfl) ?_
          exact (Fin.heq_ext_iff (by simp)).mpr (by simp)
        right_inv := fun ⟨⟨j', hj'⟩, ⟨r', hr'⟩⟩ ↦ by
          dsimp only at hr'
          refine Sigma.ext (Fin.ext (by change r' + (j' - r') = j'; omega)) ?_
          exact (Fin.heq_ext_iff (by simp [show r' + (j' - r') = j' by omega])).mpr (by dsimp) }
    rw [← Fintype.sum_sigma fL, ← Fintype.sum_sigma fR]
    refine Fintype.sum_equiv e fL fR fun ⟨⟨j, hj⟩, ⟨r, hr⟩⟩ ↦ ?_
    dsimp only at hr; dsimp only [e, fL, fR, Equiv.coe_fn_mk]
    have h1 : j + r - j = r := by omega
    have h2 : M0 - (j + r) = M0 - j - r := by omega
    rw [mul_assoc]; congr 1; congr 1
    · have hcast : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) (g₁ : Fin a₁ → Fin d) (g₂ : Fin a₂ → Fin d),
          (∀ i : Fin a₁, g₁ i = g₂ ⟨i.1, ha ▸ i.2⟩) → prev s u a₁ g₁ = prev s u a₂ g₂ := by
        rintro a₁ _ rfl g₁ g₂ h; congr 1; exact funext h
      exact (hcast h1 _ _ fun _ ↦ rfl).symm
    · have hcast : ∀ {a₁ a₂ : ℕ} (ha : a₁ = a₂) (g₁ : Fin a₁ → Fin d) (g₂ : Fin a₂ → Fin d),
          (∀ i : Fin a₁, g₁ i = g₂ ⟨i.1, ha ▸ i.2⟩) → prev u t a₁ g₁ = prev u t a₂ g₂ := by
        rintro a₁ _ rfl g₁ g₂ h; congr 1; exact funext h
      exact (hcast h2 _ _ fun i ↦ congrArg w (Fin.ext (by dsimp; omega))).symm
  rw [hLHS, hRHS, hdouble]; ring

/-- Extending ordered Chen multiplicativity to full Chen multiplicativity on $[a, b]$ via
`tensorInv`. -/
lemma chen_all_of_ordered {d N : ℕ} {a b : ℝ}
    (A : Set.Icc a b → Set.Icc a b → TruncatedTensor d N)
    (hA0 : ∀ u v ξ, A u v 0 ξ = 1) (hdiag : ∀ v, A v v = tensorOne d N)
    (hinv_lt : ∀ {u v : Set.Icc a b}, v < u → A u v = tensorInv (A v u))
    (hord : ∀ {x y z : Set.Icc a b}, x ≤ y → y ≤ z → tensorMul (A x y) (A y z) = A x z) :
    ∀ x y z : Set.Icc a b, tensorMul (A x y) (A y z) = A x z := by
  have hinv_pair : ∀ x y : Set.Icc a b, tensorMul (A x y) (A y x) = tensorOne d N := fun x y ↦ by
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have hinv : A y x = tensorInv (A x y) := hinv_lt hxy
      rw [hinv, tensorMul_tensorInv (hA0 x y)]
    · rw [hdiag x, tensorOne_mul]
    · rw [hinv_lt hyx]
      have hmul := tensorMul_tensorInv (hA0 y x)
      exact tensorMul_left_cancel (hA0 y x) (by
        rw [← tensorMul_assoc, hmul, tensorOne_mul, mul_tensorOne])
  intro x y z; rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact hord hxy hyz
    · rcases le_total x z with hxz | hzx
      · rw [← mul_tensorOne (A x z), ← hinv_pair z y, ← tensorMul_assoc, hord hxz hzy]
      · refine tensorMul_left_cancel (u := A z x) (hA0 z x) ?_
        rw [← tensorMul_assoc, hord hzx hxy, hinv_pair z y, hinv_pair z x]
  · rcases le_total y z with hyz | hzy
    · rcases le_total x z with hxz | hzx
      · refine tensorMul_left_cancel (u := A y x) (hA0 y x) ?_
        rw [← tensorMul_assoc, hinv_pair y x, tensorOne_mul, hord hyx hxz]
      · refine tensorMul_left_cancel (u := A y x) (hA0 y x) ?_
        rw [← tensorMul_assoc, hinv_pair y x, tensorOne_mul,
          ← mul_tensorOne (A y z), ← hinv_pair z x, ← tensorMul_assoc, hord hyz hzx]
    · refine tensorMul_left_cancel (u := A z x) (hA0 z x) ?_
      rw [hinv_pair z x, ← hord hzy hyx, tensorMul_assoc (A z y), ← tensorMul_assoc (A y x),
        hinv_pair y x, tensorOne_mul, hinv_pair z y]

end LyonsSewingCore

end ProbabilityTheory
