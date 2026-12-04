module

public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import PaperLib.Geometry.Convex.StarBody
public import PaperLib.MeasureTheory.Geometric.GrassmannianMeasure

import PaperLib.Geometry.Convex.DualCurvature.Basic
import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
import PaperLib.Geometry.Convex.MixedVolume.GrassmannRadon
import PaperLib.Geometry.Convex.MixedVolume.KubotaFormula
import PaperLib.Geometry.Convex.PolarSection
import PaperLib.Geometry.Convex.RadialArea

/-!
# Quermassintegral Log-Concavity and Orthogonal Projection Radial Averaging

Reusable Euclidean convex-body infrastructure connecting Alexandrov–Fenchel mixed-volume
log-concavity, orthogonal subspace embeddings `ℝ^m ↪ ℝ^d`, continuity and `O(d)`-Haar averaging
of projected radial functions via Kubota's formula, and uniform projected-radial ball containment:

* `ConvexBody.quermassintegralMixed_pred_mul_succ_le_sq`: Alexandrov–Fenchel index
  log-concavity $W_{r-1}(K) W_{r+1}(K) \le W_r(K)^2$ for $1 \le r$ and $r + 1 \le d$.
* `ConvexBody.headEmbed`, `ConvexBody.headEmbed_apply_ofLp`, `ConvexBody.headEmbed_single_zero`,
  `ConvexBody.headEmbed_mem_stdCoordSubspace`, `ConvexBody.stdCoordProj_single_zero`,
  `ConvexBody.zero_mem_interior_map_codRestrict_proj`: canonical coordinate embeddings and
  origin-interior preservation under orthogonal projection.
* `ConvexBody.continuous_radialFun_orthConjProj_headEmbed`,
  `ConvexBody.continuous_radialFun_orthConjProj_single_zero`: joint continuity of projected
  radial functions on $O(d) \times S^{m-1}$ and along $O(d)$-rotated directions $U_Q e_0$.
* `ConvexBody.quermassintegralMixed_div_unitBallVol_eq`: exact identity
  $W_{d-m}(L) / |\mathbb{B}^d| = \int_{O(d)} \rho_{(Q P_0 Q^{-1}) L}(U_Q e_0)^m\,d\gamma_d(Q)$
  for $2 \le d$, $1 \le m \le d$, and $0 \in \mathrm{int}(L)$.
* `ConvexBody.le_closedBall_of_forall_radialFun_proj_le`: uniform projected-radial upper bounds
  force containment $K \le \overline{B}(0, r)$.

## Main declarations

* `ConvexBody.quermassintegralMixed_pred_mul_succ_le_sq`
* `ConvexBody.headEmbed`, `ConvexBody.headEmbed_apply_ofLp`, `ConvexBody.headEmbed_single_zero`,
  `ConvexBody.headEmbed_mem_stdCoordSubspace`, `ConvexBody.stdCoordProj_single_zero`,
  `ConvexBody.zero_mem_interior_map_codRestrict_proj`
* `ConvexBody.continuous_radialFun_orthConjProj_headEmbed`,
  `ConvexBody.continuous_radialFun_orthConjProj_single_zero`
* `ConvexBody.quermassintegralMixed_div_unitBallVol_eq`,
  `ConvexBody.le_closedBall_of_forall_radialFun_proj_le`
-/

public section
noncomputable section

open MeasureTheory Metric Set
open scoped Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### 1. Alexandrov–Fenchel Index Log-Concavity for Quermassintegrals -/

section LogConcavity

private lemma card_filter_lt_eq {n b : ℕ} (hbn : b ≤ n) :
    (Finset.univ.filter (fun s : Fin n ↦ s.1 < b)).card = b := by
  have hbij : (Finset.univ.filter (fun s : Fin n ↦ s.1 < b)).card =
      (Finset.univ : Finset (Fin b)).card :=
    Finset.card_bij (fun s hs ↦ ⟨s.1, (Finset.mem_filter.mp hs).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.1, j.2.trans_le hbn⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

private lemma mixedVolume_eq_of_card_filter_eq {n : ℕ}
    {F G : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    [DecidableEq (ConvexBody (EuclideanSpace ℝ (Fin n)))]
    (hcard : ∀ X, (Finset.univ.filter (fun s ↦ F s = X)).card =
      (Finset.univ.filter (fun s ↦ G s = X)).card) :
    mixedVolume F = mixedVolume G := by
  have he (X : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      ∃ e : {s : Fin n // F s = X} ≃ {s : Fin n // G s = X}, True :=
    ⟨Fintype.equivOfCardEq (by simp only [Fintype.card_subtype, hcard X]), trivial⟩
  choose e _ using he
  let f : Fin n → Fin n := fun s ↦ (e (F s) ⟨s, rfl⟩).1
  have hGf : ∀ s, G (f s) = F s := fun s ↦ (e (F s) ⟨s, rfl⟩).2
  have hinj : Function.Injective f := by
    have hcast : ∀ {X Y : ConvexBody (EuclideanSpace ℝ (Fin n))} (s₂ : Fin n) (hXY : X = Y)
        (hs₂ : F s₂ = Y), (e Y ⟨s₂, hs₂⟩).1 = (e X ⟨s₂, hs₂.trans hXY.symm⟩).1 := by
      rintro X _ s₂ rfl hs₂; rfl
    intro s₁ s₂ hfs
    have hF : F s₁ = F s₂ := by rw [← hGf s₁, ← hGf s₂, hfs]
    exact congrArg Subtype.val ((e (F s₁)).injective
      (Subtype.ext ((hfs : f s₁ = f s₂).trans (hcast s₂ hF rfl))))
  rw [← mixedVolume_comp_perm G (Equiv.ofBijective f hinj.bijective_of_finite)]
  congr 1; funext s; exact (hGf s).symm

private lemma card_filter_quermassTuple {d k : ℕ} (hk : k ≤ d)
    [DecidableEq (ConvexBody (EuclideanSpace ℝ (Fin d)))]
    (K X : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    (Finset.univ.filter (fun s : Fin d ↦
        (if s.1 + k < d then K else unitBall d) = X)).card =
      (if K = X then d - k else 0) + (if unitBall d = X then k else 0) := by
  have h1 : (Finset.univ.filter (fun s : Fin d ↦ s.1 + k < d)).card = d - k := by
    rw [show Finset.univ.filter (fun s : Fin d ↦ s.1 + k < d) =
        Finset.univ.filter (fun s : Fin d ↦ s.1 < d - k) from
      by ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega]
    exact card_filter_lt_eq (Nat.sub_le d k)
  have h2 : (Finset.univ.filter (fun s : Fin d ↦ d ≤ s.1 + k)).card = k := by
    rw [show Finset.univ.filter (fun s : Fin d ↦ d ≤ s.1 + k) =
        (Finset.univ.filter (fun s : Fin d ↦ s.1 < d - k))ᶜ from
      by ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]; omega,
      Finset.card_compl, Fintype.card_fin, card_filter_lt_eq (Nat.sub_le d k)]
    omega
  rw [Finset.card_filter, Finset.sum_congr rfl fun s _ ↦
      (by by_cases h : s.1 + k < d <;> simp [h] :
        (if (if s.1 + k < d then K else unitBall d) = X then 1 else 0) =
        (if s.1 + k < d ∧ K = X then 1 else 0) +
          (if ¬ s.1 + k < d ∧ unitBall d = X then 1 else 0)),
    Finset.sum_add_distrib]
  congr 1
  · by_cases hKX : K = X <;> simp [hKX, h1]
  · by_cases hBX : unitBall d = X <;> simp [hBX, h2]

private lemma card_filter_afTuple_quermass {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d)
    [DecidableEq (ConvexBody (EuclideanSpace ℝ (Fin d)))]
    (K Z W X : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    (Finset.univ.filter (fun s : Fin d ↦
        afTuple Z W (fun i : Fin (d - 2) ↦
          if i.1 < d - (r + 1) then K else unitBall d) s = X)).card =
      (if Z = X then 1 else 0) + (if W = X then 1 else 0) +
      (if K = X then d - (r + 1) else 0) + (if unitBall d = X then r - 1 else 0) := by
  have hd2 : 2 ≤ d := by omega
  let A : Fin (d - 2) → ConvexBody (EuclideanSpace ℝ (Fin d)) := fun i ↦
    if i.1 < d - (r + 1) then K else unitBall d
  have hsum : ∀ s : Fin d, (if afTuple Z W A s = X then 1 else 0) =
      (if s.1 = 0 ∧ Z = X then 1 else 0) + (if s.1 = 1 ∧ W = X then 1 else 0) +
      (if 2 ≤ s.1 ∧ s.1 < d - (r - 1) ∧ K = X then 1 else 0) +
      (if d - (r - 1) ≤ s.1 ∧ unitBall d = X then 1 else 0) := by
    intro s; rcases s with ⟨_ | _ | m, hm⟩
    · simp [afTuple_zero hd2, show ¬(d - (r - 1) ≤ 0) by omega]
    · simp [afTuple_one hd2, show ¬(d - (r - 1) ≤ 1) by omega]
    · rw [show (⟨m + 2, hm⟩ : Fin d) = ⟨(⟨m, by omega⟩ : Fin (d - 2)).1 + 2, by omega⟩ from rfl,
        afTuple_add_two]
      dsimp only [A]; by_cases hlt : m < d - (r + 1)
      · simp [hlt, show 2 ≤ m + 2 ∧ m + 2 < d - (r - 1) by omega,
          show ¬(d - (r - 1) ≤ m + 2) by omega]
      · simp [hlt, show ¬(m + 2 < d - (r - 1)) by omega, show d - (r - 1) ≤ m + 2 by omega]
  rw [Finset.card_filter, Finset.sum_congr rfl fun s _ ↦ hsum s, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hc0 : (∑ s : Fin d, if s.1 = 0 ∧ Z = X then 1 else 0) = if Z = X then 1 else 0 := by
    by_cases h : Z = X
    · simp only [h, and_true, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
      exact Finset.card_eq_one.mpr ⟨⟨0, by omega⟩, by ext s; simp [Fin.ext_iff]⟩
    · simp [h]
  have hc1 : (∑ s : Fin d, if s.1 = 1 ∧ W = X then 1 else 0) = if W = X then 1 else 0 := by
    by_cases h : W = X
    · simp only [h, and_true, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
      exact Finset.card_eq_one.mpr ⟨⟨1, by omega⟩, by ext s; simp [Fin.ext_iff]⟩
    · simp [h]
  have hc2 : (∑ s : Fin d, if 2 ≤ s.1 ∧ s.1 < d - (r - 1) ∧ K = X then 1 else 0) =
      if K = X then d - (r + 1) else 0 := by
    by_cases h : K = X
    · simp only [h, and_true, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
      rw [show (Finset.univ.filter (fun s : Fin d ↦ 2 ≤ s.1 ∧ s.1 < d - (r - 1))).card =
          (Finset.univ : Finset (Fin (d - (r + 1)))).card from
        Finset.card_bij (fun s hs ↦ ⟨s.1 - 2, by have := (Finset.mem_filter.mp hs).2; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun s₁ hs₁ s₂ hs₂ h' ↦ Fin.ext (by
            have h1 := (Finset.mem_filter.mp hs₁).2; have h2 := (Finset.mem_filter.mp hs₂).2
            have hv := congrArg Fin.val h'; dsimp at hv; omega))
          (fun j _ ↦ ⟨⟨j.1 + 2, by have := j.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := j.2; dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩), Finset.card_univ, Fintype.card_fin]
    · simp [h]
  have hc3 : (∑ s : Fin d, if d - (r - 1) ≤ s.1 ∧ unitBall d = X then 1 else 0) =
      if unitBall d = X then r - 1 else 0 := by
    by_cases h : unitBall d = X
    · simp only [h, and_true, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
      rw [show Finset.univ.filter (fun s : Fin d ↦ d - (r - 1) ≤ s.1) =
          (Finset.univ.filter (fun s : Fin d ↦ s.1 < d - (r - 1)))ᶜ from
        by ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]; omega,
        Finset.card_compl, Fintype.card_fin, card_filter_lt_eq (Nat.sub_le d _)]
      omega
    · simp [h]
  rw [hc0, hc1, hc2, hc3]

/-- **Alexandrov–Fenchel index log-concavity for quermassintegrals**: for `1 ≤ r` and `r + 1 ≤ d`,
every convex body $K \subset \mathbb{R}^d$ satisfies $W_{r-1}(K) W_{r+1}(K) \le W_r(K)^2$. -/
theorem quermassintegralMixed_pred_mul_succ_le_sq {d r : ℕ} (hr1 : 1 ≤ r) (hrd : r + 1 ≤ d)
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) :
    quermassintegralMixed (r - 1) K * quermassintegralMixed (r + 1) K ≤
      quermassintegralMixed r K ^ 2 := by
  classical
  let B := unitBall d
  let A : Fin (d - 2) → ConvexBody (EuclideanSpace ℝ (Fin d)) := fun i ↦
    if i.1 < d - (r + 1) then K else B
  have hrew : ∀ (m : ℕ) (Z W : ConvexBody (EuclideanSpace ℝ (Fin d))), m ≤ d →
      (m = r - 1 ∧ Z = K ∧ W = K ∨ m = r ∧ Z = K ∧ W = B ∨ m = r + 1 ∧ Z = B ∧ W = B) →
      quermassintegralMixed m K = mixedVolume (afTuple Z W A) := by
    rintro m Z W hm hcases; rw [quermassintegralMixed_def]
    refine mixedVolume_eq_of_card_filter_eq fun X ↦ ?_
    rw [card_filter_quermassTuple hm, card_filter_afTuple_quermass hr1 hrd K Z W X]
    rcases hcases with ⟨hm_eq, hZ, hW⟩ | ⟨hm_eq, hZ, hW⟩ | ⟨hm_eq, hZ, hW⟩ <;>
      rw [hm_eq, hZ, hW] <;>
      by_cases hK : K = X <;> by_cases hB : B = X <;> simp [B, hK, hB] <;> omega
  rw [hrew (r - 1) K K (by omega) (Or.inl ⟨rfl, rfl, rfl⟩),
    hrew r K B (by omega) (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)),
    hrew (r + 1) B B hrd (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))]
  exact mixedVolume_afTuple_sq_ge_mul (by omega) K B A

end LogConcavity

/-! ### 2. Coordinate Subspace Embeddings and Orthogonal Projection Helpers -/

section OrthProjection

private lemma norm_euclideanSingle_one {d : ℕ} (i : Fin d) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  rw [PiLp.norm_single, norm_one]

private lemma sum_fin_lt_eq {d m : ℕ} (hm : m ≤ d) {f : Fin d → ℝ}
    (hf : ∀ k : Fin d, ¬ k.1 < m → f k = 0) :
    ∑ k : Fin d, f k = ∑ l : Fin m, f (Fin.castLE hm l) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin d ↦ k.1 < m),
    Finset.sum_eq_zero (fun k hk ↦ hf k (Finset.mem_filter.mp hk).2), add_zero]
  symm
  exact Finset.sum_nbij (Fin.castLE hm)
    (fun l _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.2⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hm h)
    (fun k hk ↦ ⟨⟨k.1, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Canonical isometric embedding $\mathbb{R}^m \hookrightarrow \mathbb{R}^d$ onto the first
$m$ coordinates ($m \le d$). -/
def headEmbed {d m : ℕ} (hm : m ≤ d) :
    EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun y := WithLp.toLp 2 fun i : Fin d ↦ if hi : i.1 < m then y.ofLp ⟨i.1, hi⟩ else 0
  map_add' y z := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    by_cases hi : i.1 < m <;> simp [hi]
  map_smul' c y := WithLp.ofLp_injective 2 <| funext fun i ↦ by
    by_cases hi : i.1 < m <;> simp [hi]
  norm_map' y := by
    simp only [PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [sum_fin_lt_eq hm (fun k hk ↦ by simp [hk])]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [l.isLt]

/-- Coordinatewise evaluation of `ConvexBody.headEmbed`. -/
@[simp] theorem headEmbed_apply_ofLp {d m : ℕ} (hm : m ≤ d) (y : EuclideanSpace ℝ (Fin m))
    (i : Fin d) :
    (headEmbed hm y).ofLp i = if hi : i.1 < m then y.ofLp ⟨i.1, hi⟩ else 0 := by rfl

/-- `ConvexBody.headEmbed` maps the first standard basis vector $e_0 \in \mathbb{R}^m$
($1 \le m \le d$) to $e_0 \in \mathbb{R}^d$. -/
theorem headEmbed_single_zero {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d) :
    headEmbed hmd (EuclideanSpace.single ⟨0, hm1⟩ (1 : ℝ)) =
      EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  apply WithLp.ofLp_injective 2; funext i
  rw [headEmbed_apply_ofLp]
  simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  by_cases hi : i.1 < m
  · simp only [hi, ↓reduceDIte, Fin.ext_iff]
  · have hi0 : i.1 ≠ 0 := fun h ↦ hi (h ▸ hm1)
    simp [hi, Fin.ext_iff, hi0]

/-- The image of `ConvexBody.headEmbed hm` lies inside `MeasureTheory.stdCoordSubspace d m hm`. -/
theorem headEmbed_mem_stdCoordSubspace {d m : ℕ} (hm : m ≤ d) (y : EuclideanSpace ℝ (Fin m)) :
    headEmbed hm y ∈ stdCoordSubspace d m hm := by
  rw [← range_stdCoordProj d m hm]
  refine ⟨headEmbed hm y, ?_⟩
  change (stdCoordProj d m hm).1 (headEmbed hm y) = headEmbed hm y
  apply WithLp.ofLp_injective 2; funext i
  rw [stdCoordProj_apply_ofLp, headEmbed_apply_ofLp]
  split_ifs <;> rfl

/-- The standard coordinate projection `stdCoordProj d m hmd` fixes $e_0$ whenever
$1 \le m \le d$. -/
theorem stdCoordProj_single_zero {d m : ℕ} (hm : 1 ≤ m) (hmd : m ≤ d) :
    (stdCoordProj d m hmd).1 (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)) =
      EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) := by
  apply WithLp.ofLp_injective 2; funext i
  rw [stdCoordProj_apply_ofLp]
  simp only [EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  by_cases hi : i.1 < m
  · simp [hi]
  · have hi0 : i ≠ ⟨0, by omega⟩ := fun h ↦ hi (by simp [h]; omega)
    simp [hi, hi0]

/-- If `0 ∈ interior (L : Set (EuclideanSpace ℝ (Fin d)))` and `PQ` is an orthogonal projection
onto an $m$-plane, then `0` lies in the interior of the codomain-restricted projected body
`L.map (PQ.1.codRestrict (LinearMap.range PQ.1.toLinearMap) _)`. -/
theorem zero_mem_interior_map_codRestrict_proj {d m : ℕ}
    (PQ : projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (L : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hL0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin d)))) :
    (0 : LinearMap.range PQ.1.toLinearMap) ∈ interior
      (L.map (PQ.1.codRestrict (LinearMap.range PQ.1.toLinearMap) fun x ↦ ⟨x, rfl⟩) :
        Set (LinearMap.range PQ.1.toLinearMap)) := by
  let W := LinearMap.range PQ.1.toLinearMap
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hL0)
  have hsub : Metric.closedBall (0 : W) r ⊆
      (L.map (PQ.1.codRestrict W fun x ↦ ⟨x, rfl⟩) : Set W) := by
    intro w hw
    have hwL : w.1 ∈ (L : Set (EuclideanSpace ℝ (Fin d))) :=
      hr_sub (by simpa [mem_closedBall_zero_iff] using hw)
    have hPw : PQ.1 w.1 = w.1 := by
      rw [← MeasureTheory.starProjection_range_eq_self_of_mem_projectionGrassmannian PQ.2]
      exact Submodule.starProjection_eq_self_iff.mpr w.2
    rw [coe_map]
    exact ⟨w.1, hwL, Subtype.ext hPw⟩
  exact interior_mono hsub (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hr_pos))

end OrthProjection

/-! ### 3. Continuity of Orthogonal-Projection Radial Functions -/

section RadialContinuity

private lemma radialFun_proj_conj_eq {d m : ℕ} (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (P : projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (L : ConvexBody (EuclideanSpace ℝ (Fin d))) (v : EuclideanSpace ℝ (Fin d)) :
    Convex.radialFun ((orthConjProj Q P).1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
        (orthToLinearIsometryEquiv Q v) =
      Convex.radialFun (P.1 '' ((orthToLinearIsometryEquiv Q).symm ''
        (L : Set (EuclideanSpace ℝ (Fin d))))) v := by
  let U := orthToLinearIsometryEquiv Q
  have himg : ((orthConjProj Q P).1 '' (L : Set (EuclideanSpace ℝ (Fin d)))) =
      U '' (P.1 '' (U.symm '' (L : Set (EuclideanSpace ℝ (Fin d))))) := by
    ext z; simp only [Set.mem_image, orthConjProj_apply]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨P.1 (U.symm x), ⟨U.symm x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩; exact ⟨x, hx, rfl⟩
  rw [himg, Convex.radialFun_image_linearIsometryEquiv, LinearIsometryEquiv.symm_apply_apply]

private lemma radialFun_mono_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S₁ S₂ : Set E} (hS₂ : IsCompact S₂) (hsub : S₁ ⊆ S₂) {u : E} (hu : u ≠ 0) :
    Convex.radialFun S₁ u ≤ Convex.radialFun S₂ u := by
  rw [Convex.radialFun_def, Convex.radialFun_def]
  by_cases hne : {c : ℝ | 0 ≤ c ∧ c • u ∈ S₁}.Nonempty
  · exact csSup_le_csSup (Convex.bddAbove_radialSet hS₂ hu) hne fun c ⟨hc, hmem⟩ ↦
      ⟨hc, hsub hmem⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact Real.sSup_nonneg fun _ h ↦ h.1

private lemma image_orthConj_subset_smul {d m : ℕ} (P₀ : projectionGrassmannian
    (EuclideanSpace ℝ (Fin d)) m) (L : ConvexBody (EuclideanSpace ℝ (Fin d)))
    {r R : ℝ} (hr_pos : 0 < r)
    (hr_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      (L : Set (EuclideanSpace ℝ (Fin d))))
    (hR_sub : ∀ x ∈ (L : Set (EuclideanSpace ℝ (Fin d))), ‖x‖ ≤ R)
    (Q₁ Q₂ : Matrix.orthogonalGroup (Fin d) ℝ) :
    let invCLM : Matrix.orthogonalGroup (Fin d) ℝ →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun Q ↦ ((orthToLinearIsometryEquiv Q).symm :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    let M : Matrix.orthogonalGroup (Fin d) ℝ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun Q ↦ P₀.1 '' ((orthToLinearIsometryEquiv Q).symm ''
        (L : Set (EuclideanSpace ℝ (Fin d))))
    M Q₁ ⊆ (1 + ‖invCLM Q₁ - invCLM Q₂‖ * R / r) • M Q₂ := by
  intro invCLM M z hz
  rcases hz with ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  set U₁ := (orthToLinearIsometryEquiv Q₁).symm
  set U₂ := (orthToLinearIsometryEquiv Q₂).symm
  set c : ℝ := ‖invCLM Q₁ - invCLM Q₂‖ * R / r
  have hc_nonneg : 0 ≤ c :=
    div_nonneg (mul_nonneg (norm_nonneg _) (le_trans (norm_nonneg x) (hR_sub x hx))) hr_pos.le
  have hc1 : 0 < 1 + c := by positivity
  let dvec := U₁ x - U₂ x
  have hd_norm : ‖dvec‖ ≤ c * r := by
    have hle : ‖dvec‖ ≤ ‖invCLM Q₁ - invCLM Q₂‖ * ‖x‖ :=
      ContinuousLinearMap.le_opNorm (invCLM Q₁ - invCLM Q₂) x
    calc ‖dvec‖ ≤ ‖invCLM Q₁ - invCLM Q₂‖ * R :=
          hle.trans (mul_le_mul_of_nonneg_left (hR_sub x hx) (norm_nonneg _))
      _ = c * r := by dsimp [c]; field_simp [hr_pos.ne']
  have hx₂_mem : U₂ x ∈ U₂ '' (L : Set (EuclideanSpace ℝ (Fin d))) := ⟨x, hx, rfl⟩
  have hc_mem : (1 + c)⁻¹ • (U₁ x) ∈ U₂ '' (L : Set (EuclideanSpace ℝ (Fin d))) := by
    have hconv : Convex ℝ (U₂ '' (L : Set (EuclideanSpace ℝ (Fin d)))) :=
      L.convex.linear_image U₂.toLinearMap
    by_cases hc0 : c = 0
    · have h0 : U₁ x = U₂ x := by
        have : ‖U₁ x - U₂ x‖ ≤ 0 := by simpa [dvec, hc0] using hd_norm
        exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
      simpa [hc0, h0] using hx₂_mem
    · have hc_pos : 0 < c := lt_of_le_of_ne hc_nonneg (Ne.symm hc0)
      have hball : c⁻¹ • dvec ∈ U₂ '' (L : Set (EuclideanSpace ℝ (Fin d))) := by
        have hnorm_in : U₂.symm (c⁻¹ • dvec) ∈
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
          rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, norm_smul,
            Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
          exact (inv_mul_le_iff₀ hc_pos).mpr (by simpa [mul_comm] using hd_norm)
        exact ⟨U₂.symm (c⁻¹ • dvec), hr_sub hnorm_in, by simp⟩
      have hlin : (1 + c)⁻¹ • U₁ x =
          (1 / (1 + c)) • U₂ x + (c / (1 + c)) • (c⁻¹ • dvec) := by
        rw [smul_smul, show c / (1 + c) * c⁻¹ = (1 + c)⁻¹ by field_simp [hc_pos.ne', hc1.ne'],
          one_div, ← smul_add, add_sub_cancel]
      rw [hlin]
      exact hconv hx₂_mem hball (by positivity) (by positivity) (by field_simp [hc1.ne'])
  refine ⟨P₀.1 ((1 + c)⁻¹ • U₁ x), ⟨(1 + c)⁻¹ • U₁ x, hc_mem, rfl⟩, ?_⟩
  dsimp only
  rw [map_smul, smul_smul, mul_inv_cancel₀ hc1.ne', one_smul]

private lemma radialFun_orthConj_diff_le {d m : ℕ} (hmd : m ≤ d)
    (L : ConvexBody (EuclideanSpace ℝ (Fin d))) {r R : ℝ} (hr_pos : 0 < r) (hR_pos : 0 < R)
    (hr_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆
      (L : Set (EuclideanSpace ℝ (Fin d))))
    (hR_sub : ∀ x ∈ (L : Set (EuclideanSpace ℝ (Fin d))), ‖x‖ ≤ R)
    (Q Q₀ : Matrix.orthogonalGroup (Fin d) ℝ) (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1) :
    let invCLM : Matrix.orthogonalGroup (Fin d) ℝ →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun A ↦ ((orthToLinearIsometryEquiv A).symm :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
    let M : Matrix.orthogonalGroup (Fin d) ℝ → Set (EuclideanSpace ℝ (Fin d)) :=
      fun A ↦ (stdCoordProj d m hmd).1 '' ((orthToLinearIsometryEquiv A).symm ''
        (L : Set (EuclideanSpace ℝ (Fin d))))
    |Convex.radialFun (M Q) (headEmbed hmd u.1) -
        Convex.radialFun (M Q₀) (headEmbed hmd u.1)| ≤
      (R ^ 2 / r) * dist (invCLM Q) (invCLM Q₀) := by
  intro invCLM M
  let P₀ := stdCoordProj d m hmd
  have hM_comp : ∀ A, IsCompact (M A) := fun A ↦
    (L.isCompact.image (orthToLinearIsometryEquiv A).symm.continuous).image P₀.1.continuous
  have hM_bound : ∀ A (v : EuclideanSpace ℝ (Fin m)), ‖v‖ = 1 →
      Convex.radialFun (M A) (headEmbed hmd v) ≤ R := fun A v hv ↦ by
    have hv1 : ‖headEmbed hmd v‖ = 1 := by rw [LinearIsometry.norm_map, hv]
    have hv_ne : headEmbed hmd v ≠ 0 := by intro h; simp [h] at hv1
    refine (radialFun_mono_set (isCompact_closedBall 0 R) ?_ hv_ne).trans
      (le_of_eq (Convex.radialFun_closedBall hR_pos.le hv1))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [mem_closedBall_zero_iff]
    calc ‖P₀.1 ((orthToLinearIsometryEquiv A).symm x)‖
        ≤ ‖P₀.1‖ * ‖(orthToLinearIsometryEquiv A).symm x‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul (MeasureTheory.norm_le_one_of_mem_projectionGrassmannian P₀.2)
          (by rw [LinearIsometryEquiv.norm_map]) (norm_nonneg _) zero_le_one
      _ ≤ R := by rw [one_mul]; exact hR_sub x hx
  have hnorm_u : ‖u.1‖ = 1 := norm_eq_of_mem_sphere u
  have hv_ne : headEmbed hmd u.1 ≠ 0 := by
    intro h; have h1 : ‖headEmbed hmd u.1‖ = 1 := by rw [LinearIsometry.norm_map, hnorm_u]
    simp [h] at h1
  set δ := dist (invCLM Q) (invCLM Q₀)
  have hc1 : 0 < 1 + δ * R / r := by positivity
  have h12 : Convex.radialFun (M Q) (headEmbed hmd u.1) ≤
      (1 + δ * R / r) * Convex.radialFun (M Q₀) (headEmbed hmd u.1) := by
    have hsub : M Q ⊆ (1 + δ * R / r) • M Q₀ := by
      have h := image_orthConj_subset_smul P₀ L hr_pos hr_sub hR_sub Q Q₀
      dsimp only at h
      simpa only [δ, dist_eq_norm] using h
    calc Convex.radialFun (M Q) (headEmbed hmd u.1)
        ≤ Convex.radialFun ((1 + δ * R / r) • M Q₀) (headEmbed hmd u.1) :=
          radialFun_mono_set ((hM_comp Q₀).smul _) hsub hv_ne
      _ = (1 + δ * R / r) * Convex.radialFun (M Q₀) (headEmbed hmd u.1) :=
          Convex.radialFun_smul_set_pos _ hc1 _
  have h21 : Convex.radialFun (M Q₀) (headEmbed hmd u.1) ≤
      (1 + δ * R / r) * Convex.radialFun (M Q) (headEmbed hmd u.1) := by
    have hsub : M Q₀ ⊆ (1 + δ * R / r) • M Q := by
      have h := image_orthConj_subset_smul P₀ L hr_pos hr_sub hR_sub Q₀ Q
      dsimp only at h
      have hdist : ‖invCLM Q₀ - invCLM Q‖ = δ := by
        dsimp [δ]; rw [dist_comm, dist_eq_norm]
      rwa [hdist] at h
    calc Convex.radialFun (M Q₀) (headEmbed hmd u.1)
        ≤ Convex.radialFun ((1 + δ * R / r) • M Q) (headEmbed hmd u.1) :=
          radialFun_mono_set ((hM_comp Q).smul _) hsub hv_ne
      _ = (1 + δ * R / r) * Convex.radialFun (M Q) (headEmbed hmd u.1) :=
          Convex.radialFun_smul_set_pos _ hc1 _
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · calc Convex.radialFun (M Q) (headEmbed hmd u.1) -
          Convex.radialFun (M Q₀) (headEmbed hmd u.1)
        ≤ (δ * R / r) * Convex.radialFun (M Q₀) (headEmbed hmd u.1) := by linarith
      _ ≤ (δ * R / r) * R := mul_le_mul_of_nonneg_left (hM_bound Q₀ u.1 hnorm_u) (by positivity)
      _ = (R ^ 2 / r) * δ := by ring
  · calc Convex.radialFun (M Q₀) (headEmbed hmd u.1) -
          Convex.radialFun (M Q) (headEmbed hmd u.1)
        ≤ (δ * R / r) * Convex.radialFun (M Q) (headEmbed hmd u.1) := by linarith
      _ ≤ (δ * R / r) * R := mul_le_mul_of_nonneg_left (hM_bound Q u.1 hnorm_u) (by positivity)
      _ = (R ^ 2 / r) * δ := by ring

/-- Joint continuity on $O(d) \times S^{m-1}$ of the projected radial function
`(Q, u) ↦ Convex.radialFun ((orthConjProj Q (stdCoordProj d m hmd)).1 '' L) (U_Q (headEmbed u))`
for any convex body `L` with `0 ∈ interior L`. -/
theorem continuous_radialFun_orthConjProj_headEmbed {d m : ℕ} (hmd : m ≤ d)
    (L : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hL0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin d)))) :
    Continuous fun p : Matrix.orthogonalGroup (Fin d) ℝ ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      Convex.radialFun ((orthConjProj p.1 (stdCoordProj d m hmd)).1 ''
          (L : Set (EuclideanSpace ℝ (Fin d))))
        (orthToLinearIsometryEquiv p.1 (headEmbed hmd p.2.1)) := by
  let P₀ := stdCoordProj d m hmd
  have hfun : (fun p : Matrix.orthogonalGroup (Fin d) ℝ ×
        Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      Convex.radialFun ((orthConjProj p.1 P₀).1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
        (orthToLinearIsometryEquiv p.1 (headEmbed hmd p.2.1))) =
      fun p ↦ Convex.radialFun
        (P₀.1 '' ((orthToLinearIsometryEquiv p.1).symm '' (L : Set (EuclideanSpace ℝ (Fin d)))))
        (headEmbed hmd p.2.1) :=
    funext fun p ↦ radialFun_proj_conj_eq p.1 P₀ L (headEmbed hmd p.2.1)
  rw [hfun, continuous_iff_continuousAt]
  rintro ⟨Q₀, u₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hL0)
  obtain ⟨R, hR_pos, hR_sub⟩ := L.isCompact.isBounded.exists_pos_norm_le
  let M : Matrix.orthogonalGroup (Fin d) ℝ → Set (EuclideanSpace ℝ (Fin d)) :=
    fun Q ↦ P₀.1 '' ((orthToLinearIsometryEquiv Q).symm '' (L : Set (EuclideanSpace ℝ (Fin d))))
  have hM_comp : ∀ Q, IsCompact (M Q) := fun Q ↦
    (L.isCompact.image (orthToLinearIsometryEquiv Q).symm.continuous).image P₀.1.continuous
  let K₀ : Set (EuclideanSpace ℝ (Fin m)) := headEmbed hmd ⁻¹' M Q₀
  have hK₀_comp : IsCompact K₀ := by
    have hclosed : IsClosed K₀ := (hM_comp Q₀).isClosed.preimage (headEmbed hmd).continuous
    refine isCompact_of_isClosed_isBounded hclosed ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨R, fun y hy ↦ ?_⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hy_eq⟩ := hy
    have hny : ‖y‖ = ‖headEmbed hmd y‖ := (LinearIsometry.norm_map (headEmbed hmd) y).symm
    rw [hny, ← hy_eq]
    calc ‖P₀.1 ((orthToLinearIsometryEquiv Q₀).symm x)‖
        ≤ 1 * ‖x‖ := (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (MeasureTheory.norm_le_one_of_mem_projectionGrassmannian P₀.2)
            (by rw [LinearIsometryEquiv.norm_map]) (norm_nonneg _) zero_le_one)
      _ ≤ R := by rw [one_mul]; exact hR_sub x hx
  have hK₀_conv : Convex ℝ K₀ :=
    (L.convex.linear_image (orthToLinearIsometryEquiv Q₀).symm.toLinearMap |>.linear_image
      P₀.1.toLinearMap).linear_preimage (headEmbed hmd).toLinearMap
  have hK₀_int : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior K₀ := by
    have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r ⊆ K₀ := by
      intro y hy
      rw [mem_closedBall_zero_iff] at hy
      have hy_in : headEmbed hmd y ∈ (orthToLinearIsometryEquiv Q₀).symm ''
          (L : Set (EuclideanSpace ℝ (Fin d))) := by
        refine ⟨orthToLinearIsometryEquiv Q₀ (headEmbed hmd y), hr_sub ?_,
          LinearIsometryEquiv.symm_apply_apply (orthToLinearIsometryEquiv Q₀) _⟩
        rw [mem_closedBall_zero_iff, LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]
        exact hy
      have hPy : P₀.1 (headEmbed hmd y) = headEmbed hmd y := by
        rw [coe_stdCoordProj]
        exact Submodule.starProjection_eq_self_iff.mpr (headEmbed_mem_stdCoordSubspace hmd y)
      exact ⟨headEmbed hmd y, hy_in, hPy⟩
    exact interior_mono hsub (mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 hr_pos))
  have hK₀_star := Convex.isStarBody_of_isCompact_convex hK₀_comp hK₀_conv hK₀_int
  have hrad_K₀ : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      Convex.radialFun (M Q₀) (headEmbed hmd u.1) = Convex.radialFun K₀ u.1 := fun u ↦ by
    rw [Convex.radialFun_def, Convex.radialFun_def]
    congr 1; ext c; simp [K₀, map_smul]
  have hcont_u : Continuous fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      Convex.radialFun (M Q₀) (headEmbed hmd u.1) := by
    simp_rw [hrad_K₀]; exact hK₀_star.continuous_radialFun
  let invCLM : Matrix.orthogonalGroup (Fin d) ℝ →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun Q ↦ ((orthToLinearIsometryEquiv Q).symm :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))
  have hcont_Q : Continuous invCLM := by
    refine ((continuous_orthToLinearIsometryEquiv d).comp continuous_inv).congr fun Q ↦ ?_
    ext x; dsimp only [Function.comp_apply, invCLM]; rw [map_inv]; rfl
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hu₀_nhd := Metric.tendsto_nhds.mp (hcont_u.continuousAt (x := u₀)) (ε / 2) (half_pos hε)
  let C : ℝ := R ^ 2 / r + 1
  have hC_pos : 0 < C := by positivity
  have hQ₀_nhd := Metric.tendsto_nhds.mp (hcont_Q.continuousAt (x := Q₀))
    (ε / (2 * C)) (div_pos hε (by positivity))
  rw [nhds_prod_eq]
  refine Filter.Eventually.mono (hQ₀_nhd.prod_mk hu₀_nhd) ?_
  rintro ⟨Q, u⟩ ⟨hQ, hu⟩
  have hdiff_bound := radialFun_orthConj_diff_le hmd L hr_pos hR_pos hr_sub hR_sub Q Q₀ u
  have hQ_lt : (R ^ 2 / r) * dist (invCLM Q) (invCLM Q₀) < ε / 2 := by
    calc (R ^ 2 / r) * dist (invCLM Q) (invCLM Q₀) ≤ C * dist (invCLM Q) (invCLM Q₀) :=
          mul_le_mul_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 1 by norm_num]) dist_nonneg
      _ < C * (ε / (2 * C)) := mul_lt_mul_of_pos_left hQ hC_pos
      _ = ε / 2 := by field_simp [hC_pos.ne']
  calc dist (Convex.radialFun (M Q) (headEmbed hmd u.1))
        (Convex.radialFun (M Q₀) (headEmbed hmd u₀.1))
      ≤ dist (Convex.radialFun (M Q) (headEmbed hmd u.1))
          (Convex.radialFun (M Q₀) (headEmbed hmd u.1)) +
        dist (Convex.radialFun (M Q₀) (headEmbed hmd u.1))
          (Convex.radialFun (M Q₀) (headEmbed hmd u₀.1)) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add
          (by rw [Real.dist_eq]; exact hdiff_bound.trans_lt hQ_lt) hu
    _ = ε := add_halves ε

/-- Continuity on $O(d)$ of the rotated projected radial function along $U_Q e_0$ for any
$1 \le m \le d$ and convex body `L` with `0 ∈ interior L`. -/
theorem continuous_radialFun_orthConjProj_single_zero {d m : ℕ} (hm1 : 1 ≤ m) (hmd : m ≤ d)
    (L : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hL0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin d)))) :
    Continuous fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      Convex.radialFun ((orthConjProj Q (stdCoordProj d m hmd)).1 ''
          (L : Set (EuclideanSpace ℝ (Fin d))))
        (orthToLinearIsometryEquiv Q (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))) := by
  let e0m : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hm1⟩ (1 : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right, norm_euclideanSingle_one]⟩
  refine ((continuous_radialFun_orthConjProj_headEmbed hmd L hL0).comp
    (continuous_id.prodMk (continuous_const (y := e0m)))).congr fun Q ↦ ?_
  dsimp only [Function.comp_apply, id_eq, e0m]
  rw [headEmbed_single_zero hm1 hmd]

end RadialContinuity

/-! ### 4. Orthogonal Haar Averaging via Kubota's Formula and Ball Containment -/

section RadialAveraging

private def headBlockMatrix {d m : ℕ} (_hm : m ≤ d) (A : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.1 < m then
      if hj : j.1 < m then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i = j then 1 else 0

private lemma headBlockMatrix_one {d m : ℕ} (hm : m ≤ d) :
    headBlockMatrix hm (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j
  simp only [headBlockMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · have hiff : (⟨i.1, hi⟩ : Fin m) = ⟨j.1, hj⟩ ↔ i = j := by
      simp only [Fin.ext_iff]
    by_cases hij : i = j <;> simp [hi, hj, hij, mt hiff.mp]
  · simp [hi, hj, show i ≠ j from fun h ↦ hj (h ▸ hi)]
  · simp [hi, show i ≠ j from fun h ↦ hi (h.symm ▸ hj)]
  · simp [hi]

private lemma headBlockMatrix_transpose {d m : ℕ} (hm : m ≤ d)
    (A : Matrix (Fin m) (Fin m) ℝ) :
    (headBlockMatrix hm A)ᵀ = headBlockMatrix hm Aᵀ := by
  ext i j
  simp only [headBlockMatrix, Matrix.transpose_apply, Matrix.of_apply]
  by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
  · simp [hi, hj]
  · simp [hi, hj, show j ≠ i from fun h ↦ hj (h ▸ hi)]
  · have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    simp [hi, hj, hij]
  · simp [hi, hj, eq_comm]

private lemma headBlockMatrix_mul {d m : ℕ} (hm : m ≤ d) (A B : Matrix (Fin m) (Fin m) ℝ) :
    headBlockMatrix hm (A * B) = headBlockMatrix hm A * headBlockMatrix hm B := by
  ext i j
  simp only [Matrix.mul_apply, headBlockMatrix, Matrix.of_apply]
  by_cases hi : i.1 < m
  · by_cases hj : j.1 < m
    · simp only [hi, hj, ↓reduceDIte]; symm
      rw [sum_fin_lt_eq hm (fun k hk ↦ by simp [hk])]
      exact Finset.sum_congr rfl fun l _ ↦ by simp [l.isLt]
    · simp only [hi, hj, ↓reduceDIte]; symm
      exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : k.1 < m
        · simp [hk]
        · simp [hk]
  · simp only [hi, ↓reduceDIte]; symm
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · by_cases hij : i = j
      · subst hij; simp [hi]
      · simp [hi, hij]
    · intro k _ hki
      simp [show i ≠ k from hki.symm]

private def orthHeadEmbed {d m : ℕ} (hm : m ≤ d) :
    Matrix.orthogonalGroup (Fin m) ℝ →* Matrix.orthogonalGroup (Fin d) ℝ where
  toFun A :=
    ⟨headBlockMatrix hm A.1, by
      rw [Matrix.mem_orthogonalGroup_iff, headBlockMatrix_transpose, ← headBlockMatrix_mul,
        (Matrix.mem_orthogonalGroup_iff _ _).mp A.2, headBlockMatrix_one]⟩
  map_one' := Subtype.ext (headBlockMatrix_one hm)
  map_mul' A B := Subtype.ext (headBlockMatrix_mul hm A.1 B.1)

private lemma orthToLinearIsometryEquiv_orthHeadEmbed_headEmbed {d m : ℕ} (hm : m ≤ d)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    orthToLinearIsometryEquiv (orthHeadEmbed hm A) (headEmbed hm y) =
      headEmbed hm (orthToLinearIsometryEquiv A y) := by
  apply WithLp.ofLp_injective 2; funext i
  rw [orthToLinearIsometryEquiv_apply, headEmbed_apply_ofLp]
  change (headBlockMatrix hm A.1 *ᵥ (headEmbed hm y).ofLp) i = _
  rw [Matrix.mulVec, dotProduct]
  by_cases hi : i.1 < m
  · simp only [hi, ↓reduceDIte]
    rw [sum_fin_lt_eq hm (fun k hk ↦ by simp [headBlockMatrix, hi, hk])]
    simp only [orthToLinearIsometryEquiv_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp [headBlockMatrix, hi, l.isLt, headEmbed_apply_ofLp]
  · simp only [hi, ↓reduceDIte]
    exact Finset.sum_eq_zero fun k _ ↦ by
      by_cases hk : k.1 < m
      · have hik : i ≠ k := fun h ↦ hi (h ▸ hk)
        simp [headBlockMatrix, hi, hik]
      · simp [headBlockMatrix, hi, hk, headEmbed_apply_ofLp]

private lemma orthConjProj_orthHeadEmbed_stdCoordProj {d m : ℕ} (hm : m ≤ d)
    (A : Matrix.orthogonalGroup (Fin m) ℝ) :
    orthConjProj (orthHeadEmbed hm A) (stdCoordProj d m hm) = stdCoordProj d m hm := by
  have hcomm : ∀ x : EuclideanSpace ℝ (Fin d),
      orthToLinearIsometryEquiv (orthHeadEmbed hm A) ((stdCoordProj d m hm).1 x) =
        (stdCoordProj d m hm).1 (orthToLinearIsometryEquiv (orthHeadEmbed hm A) x) := by
    intro x; apply WithLp.ofLp_injective 2; funext i
    rw [orthToLinearIsometryEquiv_apply, stdCoordProj_apply_ofLp]
    change (headBlockMatrix hm A.1 *ᵥ ((stdCoordProj d m hm).1 x).ofLp) i = _
    rw [Matrix.mulVec, dotProduct, orthToLinearIsometryEquiv_apply]
    change ∑ k : Fin d, headBlockMatrix hm A.1 i k * ((stdCoordProj d m hm).1 x).ofLp k =
      if i.1 < m then (headBlockMatrix hm A.1 *ᵥ x.ofLp) i else 0
    by_cases hi : i.1 < m
    · simp only [hi, ↓reduceIte, Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [stdCoordProj_apply_ofLp]
        by_cases hk : k.1 < m <;> simp [headBlockMatrix, hi, hk]
    · simp only [hi, ↓reduceIte]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [stdCoordProj_apply_ofLp]
        by_cases hk : k.1 < m
        · simp [headBlockMatrix, hi, hk, show i ≠ k from fun h ↦ hi (h ▸ hk)]
        · simp [hk]
  apply Subtype.ext; refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [orthConjProj_apply]
  have h1 := hcomm ((orthToLinearIsometryEquiv (orthHeadEmbed hm A)).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h1
  exact h1

private def projRangeIso {d m : ℕ} (hm : m ≤ d) (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ]
      LinearMap.range (orthConjProj Q (stdCoordProj d m hm)).1.toLinearMap where
  toFun y := ⟨orthToLinearIsometryEquiv Q (headEmbed hm y), by
    rw [range_orthConjProj, range_stdCoordProj]
    exact ⟨headEmbed hm y, headEmbed_mem_stdCoordSubspace hm y, rfl⟩⟩
  invFun z := WithLp.toLp 2 fun k : Fin m ↦
    ((orthToLinearIsometryEquiv Q).symm z.1).ofLp (Fin.castLE hm k)
  left_inv y := WithLp.ofLp_injective 2 <| funext fun k ↦ by
    dsimp only
    rw [WithLp.ofLp_toLp, LinearIsometryEquiv.symm_apply_apply, headEmbed_apply_ofLp]
    simp only [Fin.val_castLE, k.isLt, ↓reduceDIte]
  right_inv z := by
    apply Subtype.ext
    have hz : (orthToLinearIsometryEquiv Q).symm z.1 ∈ stdCoordSubspace d m hm := by
      rcases ((range_orthConjProj Q (stdCoordProj d m hm)) ▸ z.2 :
          z.1 ∈ (LinearMap.range (stdCoordProj d m hm).1.toLinearMap).map
            (orthToLinearIsometryEquiv Q).toLinearMap) with ⟨w, hw, hwz⟩
      have hww : (orthToLinearIsometryEquiv Q).symm z.1 = w :=
        (orthToLinearIsometryEquiv Q).injective
          (by rw [LinearIsometryEquiv.apply_symm_apply]; exact hwz.symm)
      rwa [hww, ← range_stdCoordProj d m hm]
    have hPz : (stdCoordProj d m hm).1 ((orthToLinearIsometryEquiv Q).symm z.1) =
        (orthToLinearIsometryEquiv Q).symm z.1 := by
      rw [coe_stdCoordProj]; exact Submodule.starProjection_eq_self_iff.mpr hz
    have hhead : headEmbed hm (WithLp.toLp 2 fun k : Fin m ↦
        ((orthToLinearIsometryEquiv Q).symm z.1).ofLp (Fin.castLE hm k)) =
        (orthToLinearIsometryEquiv Q).symm z.1 := by
      apply WithLp.ofLp_injective 2; funext i
      rw [headEmbed_apply_ofLp]
      by_cases hi : i.1 < m
      · simp only [hi, ↓reduceDIte]; rfl
      · simp only [hi, ↓reduceDIte]
        have hi0 := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v.ofLp i) hPz
        rw [stdCoordProj_apply_ofLp, ite_eq_right hi] at hi0
        exact hi0
    change orthToLinearIsometryEquiv Q (headEmbed hm _) = z.1
    rw [hhead, LinearIsometryEquiv.apply_symm_apply]
  map_add' y₁ y₂ := Subtype.ext (by simp [map_add])
  map_smul' c y := Subtype.ext (by simp [map_smul])
  norm_map' y := by
    change ‖orthToLinearIsometryEquiv Q (headEmbed hm y)‖ = ‖y‖
    rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

private lemma integral_orthSphereAction_eq_integral_uniformSphereMeasure {m : ℕ} (hm : 1 ≤ m)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ} (hf : Continuous f) :
    ∫ A : Matrix.orthogonalGroup (Fin m) ℝ,
        f (orthSphereAction A ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), by
          rw [Metric.mem_sphere, dist_zero_right, norm_euclideanSingle_one]⟩)
        ∂orthogonalHaarProbMeasure m =
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1, f u
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := inferInstance
  let e0 : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right, norm_euclideanSingle_one]⟩
  let γ := orthogonalHaarProbMeasure m
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  let F : Matrix.orthogonalGroup (Fin m) ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ :=
    fun p ↦ f (orthSphereAction p.1 p.2)
  have hact_cont : Continuous fun p : Matrix.orthogonalGroup (Fin m) ℝ ×
      Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦ orthSphereAction p.1 p.2 :=
    (((continuous_orthToLinearIsometryEquiv m).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hF_int : Integrable F (γ.prod σ) :=
    (hf.comp hact_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hLHS : ∫ A, ∫ u, F (A, u) ∂σ ∂γ = ∫ u, f u ∂σ := by
    have hinner : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ,
        ∫ u, F (A, u) ∂σ = ∫ u, f u ∂σ := fun A ↦ by
      have hmeasA : Measurable (orthSphereAction A) :=
        (((orthToLinearIsometryEquiv A).continuous.comp
          continuous_subtype_val).subtype_mk _).measurable
      have hmapA : σ.map (orthSphereAction A) = σ :=
        (orthToLinearIsometryEquiv A).map_uniformSphereMeasure
      change ∫ u, f (orthSphereAction A u) ∂σ = ∫ u, f u ∂σ
      rw [← integral_map hmeasA.aemeasurable hf.aestronglyMeasurable, hmapA]
    simp_rw [hinner]; rw [integral_const, probReal_univ, one_smul]
  have hRHS : ∫ u, ∫ A, F (A, u) ∂γ ∂σ = ∫ A, f (orthSphereAction A e0) ∂γ := by
    have hinner : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        ∫ A, F (A, u) ∂γ = ∫ A, f (orthSphereAction A e0) ∂γ := fun u ↦ by
      obtain ⟨R, hR⟩ := exists_orth_apply_single_zero hm u
      have heq : (fun A ↦ F (A, u)) = fun A ↦ f (orthSphereAction (A * R) e0) := funext fun A ↦ by
        dsimp only [F]
        congr 1; apply Subtype.ext
        rw [coe_orthSphereAction, coe_orthSphereAction, map_mul]
        change orthToLinearIsometryEquiv A u.1 =
          orthToLinearIsometryEquiv A (orthToLinearIsometryEquiv R e0.1)
        rw [hR]
      rw [heq, integral_mul_right_eq_self (fun A ↦ f (orthSphereAction A e0)) R]
    simp_rw [hinner]; rw [integral_const, probReal_univ, one_smul]
  rw [← hRHS, ← integral_integral_swap hF_int, hLHS]

private lemma projVol_div_unitBallVol_eq_integral_orthHeadEmbed {d m : ℕ} (hm1 : 1 ≤ m)
    (hmd : m ≤ d) (L : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hL0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin d))))
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) :
    L.projVol (orthConjProj Q (stdCoordProj d m hmd)) / unitBallVol m =
      ∫ A : Matrix.orthogonalGroup (Fin m) ℝ,
        Convex.radialFun ((orthConjProj Q (stdCoordProj d m hmd)).1 ''
            (L : Set (EuclideanSpace ℝ (Fin d))))
          (orthToLinearIsometryEquiv (Q * orthHeadEmbed hmd A)
            (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))) ^ m
        ∂orthogonalHaarProbMeasure m := by
  let P₀ := stdCoordProj d m hmd
  let PQ := orthConjProj Q P₀
  let e0d : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e0m : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hm1⟩ (1 : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right, norm_euclideanSingle_one]⟩
  have he0_eq : headEmbed hmd e0m.1 = e0d := headEmbed_single_zero hm1 hmd
  let W := LinearMap.range PQ.1.toLinearMap
  have hdimW : Module.finrank ℝ W = m := finrank_range_of_mem_projectionGrassmannian PQ.2
  have hW_nontriv : Nontrivial W := Module.finrank_pos_iff.mp (hdimW ▸ hm1)
  let KP : Set W := Subtype.val ⁻¹' (PQ.1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
  let Pcod : EuclideanSpace ℝ (Fin d) →L[ℝ] W := PQ.1.codRestrict W fun x ↦ ⟨x, rfl⟩
  have hKP_eq : KP = Pcod '' (L : Set (EuclideanSpace ℝ (Fin d))) := Set.ext fun _ ↦
    ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, Subtype.ext hxy⟩,
      fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, congrArg Subtype.val hxy⟩⟩
  have hKP_comp : IsCompact KP := by rw [hKP_eq]; exact L.isCompact.image Pcod.continuous
  have hKP_conv : Convex ℝ KP := by rw [hKP_eq]; exact L.convex.linear_image Pcod.toLinearMap
  have hKP_int : (0 : W) ∈ interior KP := by
    have hint := zero_mem_interior_map_codRestrict_proj PQ L hL0
    rwa [coe_map, ← hKP_eq] at hint
  have hKP_star : Convex.IsStarBody KP :=
    Convex.isStarBody_of_isCompact_convex hKP_comp hKP_conv hKP_int
  have hproj_eq : L.projVol PQ =
      (m : ℝ)⁻¹ * ∫ v : Metric.sphere (0 : W) 1,
        Convex.radialFun KP v.1 ^ m ∂(volume : Measure W).toSphere := by
    rw [projVol_def]
    have hdv := Convex.dualMixedVolume_self_eq_volumeReal (E := W) 0 hKP_star
    rw [Convex.dualMixedVolume_def, hdimW] at hdv
    have hnorm : ∀ v : Metric.sphere (0 : W) 1,
        Convex.radialFun KP v.1 ^ (0 : ℝ) * Convex.radialFun KP v.1 ^ ((m : ℝ) - 0) =
          Convex.radialFun KP v.1 ^ m := fun v ↦ by simp [Real.rpow_natCast]
    simp_rw [hnorm] at hdv
    exact hdv.symm
  let iso := projRangeIso hmd Q
  have hballW : (volume : Measure W).real (Metric.ball (0 : W) 1) = unitBallVol m := by
    have hpre : iso.symm.toMeasurableEquiv ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1 = Metric.ball (0 : W) 1 := by
      ext w; simp [Metric.mem_ball, dist_zero_right]
    rw [Measure.real_def, unitBallVol_def, Measure.real_def, ← hpre,
      iso.symm.measurePreserving.measure_preimage_equiv (f := iso.symm.toMeasurableEquiv)]
  have htoSphere_univ : (volume : Measure W).toSphere.real Set.univ = (m : ℝ) * unitBallVol m := by
    rw [Measure.toSphere_real_apply_univ, hdimW, hballW]
  have hdiv_vol : L.projVol PQ / unitBallVol m =
      ∫ v : Metric.sphere (0 : W) 1, Convex.radialFun KP v.1 ^ m
        ∂TauCeti.Probability.uniformSphereMeasure W := by
    rw [hproj_eq, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
      smul_eq_mul, ENNReal.toReal_inv, ← Measure.real_def, htoSphere_univ]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hv_ne : unitBallVol m ≠ 0 := (unitBallVol_pos m).ne'
    field_simp [hm_ne, hv_ne]
  let sphMap : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → Metric.sphere (0 : W) 1 :=
    Subtype.map iso fun x hx ↦ by simpa using hx
  have hmap_unif : (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))).map
      sphMap = TauCeti.Probability.uniformSphereMeasure W := iso.map_uniformSphereMeasure
  have hsph_meas : Measurable sphMap :=
    ((iso.continuous.comp continuous_subtype_val).subtype_mk _).measurable
  rw [hdiv_vol, ← hmap_unif,
    integral_map (f := fun v : Metric.sphere (0 : W) 1 ↦ Convex.radialFun KP v.1 ^ m)
      hsph_meas.aemeasurable ((hKP_star.continuous_radialFun).pow m).aestronglyMeasurable]
  have hrad_iso : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
      Convex.radialFun KP (sphMap y).1 ^ m =
        Convex.radialFun (PQ.1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
          (orthToLinearIsometryEquiv Q (headEmbed hmd y.1)) ^ m := fun y ↦ by
    rw [Convex.radialFun_def, Convex.radialFun_def]
    refine congrArg (· ^ m) (congrArg sSup (Set.ext fun c ↦ ?_))
    simp [KP, sphMap, iso, projRangeIso]
  simp_rw [hrad_iso]
  have hcont_y : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 ↦
      Convex.radialFun (PQ.1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
        (orthToLinearIsometryEquiv Q (headEmbed hmd y.1)) ^ m :=
    ((continuous_radialFun_orthConjProj_headEmbed hmd L hL0).comp
      (continuous_const.prodMk continuous_id)).pow m
  rw [← integral_orthSphereAction_eq_integral_uniformSphereMeasure hm1 hcont_y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  dsimp only
  rw [coe_orthSphereAction, show EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) = headEmbed hmd e0m.1
      from he0_eq.symm, map_mul]
  change Convex.radialFun (PQ.1 '' _)
      (orthToLinearIsometryEquiv Q (headEmbed hmd (orthToLinearIsometryEquiv A e0m.1))) ^ m =
    Convex.radialFun (PQ.1 '' _) (orthToLinearIsometryEquiv Q
      (orthToLinearIsometryEquiv (orthHeadEmbed hmd A) (headEmbed hmd e0m.1))) ^ m
  rw [orthToLinearIsometryEquiv_orthHeadEmbed_headEmbed]

/-- **Projected radial-power integral formula**: for $2 \le d$, $1 \le m \le d$, and any convex body
$L \subset \mathbb{R}^d$ with $0 \in \mathrm{int}(L)$,
$$W_{d-m}(L) / |\mathbb{B}^d| =
  \int_{O(d)} \rho_{(Q P_0 Q^{-1}) L}(U_Q e_0)^m \, d\gamma_d(Q).$$ -/
theorem quermassintegralMixed_div_unitBallVol_eq {d m : ℕ} (hd : 2 ≤ d) (hm1 : 1 ≤ m)
    (hmd : m ≤ d) (L : ConvexBody (EuclideanSpace ℝ (Fin d)))
    (hL0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (L : Set (EuclideanSpace ℝ (Fin d)))) :
    quermassintegralMixed (d - m) L / unitBallVol d =
      ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
        Convex.radialFun ((orthConjProj Q (stdCoordProj d m hmd)).1 ''
            (L : Set (EuclideanSpace ℝ (Fin d))))
          (orthToLinearIsometryEquiv Q (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ))) ^ m
        ∂orthogonalHaarProbMeasure d := by
  let P₀ := stdCoordProj d m hmd
  let e0d : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  let e0m : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
    ⟨EuclideanSpace.single ⟨0, hm1⟩ (1 : ℝ), by
      rw [Metric.mem_sphere, dist_zero_right, norm_euclideanSingle_one]⟩
  have he0_eq : headEmbed hmd e0m.1 = e0d := headEmbed_single_zero hm1 hmd
  by_cases hfull : m = d
  · subst hfull
    have : Nonempty (Fin m) := ⟨⟨0, hm1⟩⟩
    have : Nontrivial (EuclideanSpace ℝ (Fin m)) := inferInstance
    rw [Nat.sub_self, quermassintegralMixed_zero (by omega)]
    have hstar : Convex.IsStarBody (L : Set (EuclideanSpace ℝ (Fin m))) :=
      Convex.isStarBody_of_isCompact_convex L.isCompact L.convex hL0
    have hvol : (volume : Measure (EuclideanSpace ℝ (Fin m))).real
          (L : Set (EuclideanSpace ℝ (Fin m))) / unitBallVol m =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin m))) u.1 ^ m
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) := by
      have hdv := Convex.dualMixedVolume_self_eq_volumeReal (E := EuclideanSpace ℝ (Fin m)) 0 hstar
      rw [Convex.dualMixedVolume_def, finrank_euclideanSpace_fin] at hdv
      have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
          Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin m))) u.1 ^ (0 : ℝ) *
            Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin m))) u.1 ^ ((m : ℝ) - 0) =
          Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin m))) u.1 ^ m := fun u ↦ by
        simp [Real.rpow_natCast]
      simp_rw [hnorm] at hdv
      rw [← hdv, TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_inv, ← Measure.real_def, toSphere_volume_real_univ m]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hv_ne : unitBallVol m ≠ 0 := (unitBallVol_pos m).ne'
      field_simp [hm_ne, hv_ne]
    rw [hvol, ← integral_orthSphereAction_eq_integral_uniformSphereMeasure hm1
        (f := fun u ↦ Convex.radialFun (L : Set (EuclideanSpace ℝ (Fin m))) u.1 ^ m)
        ((hstar.continuous_radialFun).pow m)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun Q ↦ ?_)
    have hfr : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
    have hP0_eq : P₀.1 = ContinuousLinearMap.id ℝ _ := by
      have hmem : P₀.1 ∈ projectionGrassmannian (EuclideanSpace ℝ (Fin m))
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin m))) := by
        rw [hfr]; exact P₀.2
      rw [MeasureTheory.projectionGrassmannian_finrank] at hmem
      exact Set.mem_singleton_iff.mp hmem
    have hPQid : (orthConjProj Q P₀).1 = ContinuousLinearMap.id ℝ _ := by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      simp [orthConjProj_apply, hP0_eq]
    dsimp only
    rw [coe_orthSphereAction]
    change Convex.radialFun (L : Set _) (orthToLinearIsometryEquiv Q e0m.1) ^ m =
      Convex.radialFun ((orthConjProj Q P₀).1 '' (L : Set _))
        (orthToLinearIsometryEquiv Q e0d) ^ m
    rw [hPQid, ContinuousLinearMap.coe_id', Set.image_id]
  · have hm_lt : m ≤ d - 1 := by omega
    rw [kubota_formula hd m hm1 hm_lt L, MeasureTheory.grassmannianMeasure_def]
    have hdiv : (unitBallVol d / unitBallVol m) *
          (∫ P, L.projVol P ∂(orthogonalHaarProbMeasure d).map (fun Q ↦ orthConjProj Q P₀)) /
          unitBallVol d =
        ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
          L.projVol (orthConjProj Q P₀) / unitBallVol m ∂orthogonalHaarProbMeasure d := by
      rw [integral_map (measurable_orthConjProj_left P₀).aemeasurable
          (continuous_projVol_right L).aestronglyMeasurable]
      have hVd : unitBallVol d ≠ 0 := (unitBallVol_pos d).ne'
      have hVm : unitBallVol m ≠ 0 := (unitBallVol_pos m).ne'
      calc (unitBallVol d / unitBallVol m) *
            (∫ Q : Matrix.orthogonalGroup (Fin d) ℝ, L.projVol (orthConjProj Q P₀)
              ∂orthogonalHaarProbMeasure d) / unitBallVol d
          = (unitBallVol m)⁻¹ *
              ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ, L.projVol (orthConjProj Q P₀)
                ∂orthogonalHaarProbMeasure d := by
            field_simp [hVd, hVm]
        _ = ∫ Q : Matrix.orthogonalGroup (Fin d) ℝ,
              L.projVol (orthConjProj Q P₀) / unitBallVol m ∂orthogonalHaarProbMeasure d := by
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun Q ↦ ?_)
            ring
    rw [hdiv]
    dsimp only [P₀]
    simp_rw [projVol_div_unitBallVol_eq_integral_orthHeadEmbed hm1 hmd L hL0]
    let F : Matrix.orthogonalGroup (Fin d) ℝ × Matrix.orthogonalGroup (Fin m) ℝ → ℝ :=
      fun p ↦ Convex.radialFun ((orthConjProj p.1 P₀).1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
        (orthToLinearIsometryEquiv (p.1 * orthHeadEmbed hmd p.2) e0d) ^ m
    have hF_eq : F = fun p ↦ Convex.radialFun
        ((orthConjProj p.1 P₀).1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
        (orthToLinearIsometryEquiv p.1 (headEmbed hmd (orthSphereAction p.2 e0m).1)) ^ m :=
      funext fun p ↦ by
        dsimp only [F]
        rw [coe_orthSphereAction, ← he0_eq, map_mul]
        change Convex.radialFun _ (orthToLinearIsometryEquiv p.1
            (orthToLinearIsometryEquiv (orthHeadEmbed hmd p.2) (headEmbed hmd e0m.1))) ^ m =
          Convex.radialFun _ (orthToLinearIsometryEquiv p.1
            (headEmbed hmd (orthToLinearIsometryEquiv p.2 e0m.1))) ^ m
        rw [orthToLinearIsometryEquiv_orthHeadEmbed_headEmbed]
    let act : Matrix.orthogonalGroup (Fin d) ℝ × Matrix.orthogonalGroup (Fin m) ℝ →
        Matrix.orthogonalGroup (Fin d) ℝ × Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 :=
      fun p ↦ (p.1, orthSphereAction p.2 e0m)
    have hact_cont : Continuous act :=
      continuous_fst.prodMk
        ((((continuous_orthToLinearIsometryEquiv m).comp continuous_snd).clm_apply
          continuous_const).subtype_mk _)
    have hF_cont : Continuous F := by
      rw [hF_eq]
      exact ((continuous_radialFun_orthConjProj_headEmbed hmd L hL0).comp hact_cont).pow m
    have hF_int : Integrable F ((orthogonalHaarProbMeasure d).prod (orthogonalHaarProbMeasure m)) :=
      hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
    rw [show (∫ Q, ∫ A, F (Q, A) ∂orthogonalHaarProbMeasure m ∂orthogonalHaarProbMeasure d) =
        ∫ A, ∫ Q, F (Q, A) ∂orthogonalHaarProbMeasure d ∂orthogonalHaarProbMeasure m from
      integral_integral_swap hF_int]
    have hinner : ∀ A : Matrix.orthogonalGroup (Fin m) ℝ,
        ∫ Q, F (Q, A) ∂orthogonalHaarProbMeasure d =
          ∫ Q, Convex.radialFun ((orthConjProj Q P₀).1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
            (orthToLinearIsometryEquiv Q e0d) ^ m ∂orthogonalHaarProbMeasure d := fun A ↦ by
      have hconj : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
          orthConjProj Q P₀ = orthConjProj (Q * orthHeadEmbed hmd A) P₀ := fun Q ↦ by
        rw [orthConjProj_mul, orthConjProj_orthHeadEmbed_stdCoordProj]
      have hFA : (fun Q ↦ F (Q, A)) =
          fun Q ↦ Convex.radialFun ((orthConjProj (Q * orthHeadEmbed hmd A) P₀).1 ''
            (L : Set (EuclideanSpace ℝ (Fin d))))
            (orthToLinearIsometryEquiv (Q * orthHeadEmbed hmd A) e0d) ^ m :=
        funext fun Q ↦ by dsimp only [F]; rw [hconj Q]
      rw [hFA]
      exact integral_mul_right_eq_self
        (fun Q ↦ Convex.radialFun ((orthConjProj Q P₀).1 '' (L : Set (EuclideanSpace ℝ (Fin d))))
          (orthToLinearIsometryEquiv Q e0d) ^ m) (orthHeadEmbed hmd A)
    simp_rw [hinner, integral_const, probReal_univ, one_smul]
    rfl

/-- **Uniform projected-radial ball containment**: if $1 \le d$, `Q₀` fixes $e_0$, and every rotated
projection `(orthConjProj g Q₀)(K)` has radial function $\le r$ along $U_g e_0$, then
$K \le \overline{B}(0, r)$. -/
theorem le_closedBall_of_forall_radialFun_proj_le {d m : ℕ} (hd : 1 ≤ d)
    (Q₀ : projectionGrassmannian (EuclideanSpace ℝ (Fin d)) m)
    (hQ₀e : Q₀.1 (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) =
      EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))
    (K : ConvexBody (EuclideanSpace ℝ (Fin d))) {r : ℝ} (hr : 0 ≤ r)
    (hle : ∀ g : Matrix.orthogonalGroup (Fin d) ℝ,
      Convex.radialFun ((orthConjProj g Q₀).1 '' (K : Set (EuclideanSpace ℝ (Fin d))))
        (orthToLinearIsometryEquiv g (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))) ≤ r) :
    K ≤ closedBall 0 _ hr := by
  intro x hx
  rw [mem_closedBall, dist_zero_right]
  by_cases hx0 : x = 0
  · subst hx0; simpa using hr
  · let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)]
    have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
    obtain ⟨g, hg⟩ := exists_orth_apply_single_zero hd ⟨u, by simpa [dist_zero_right] using hu_norm⟩
    have hg' : orthToLinearIsometryEquiv g (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ)) = u := hg
    have hQg_u : (orthConjProj g Q₀).1 u = u := by
      calc (orthConjProj g Q₀).1 u
          = orthToLinearIsometryEquiv g (Q₀.1 ((orthToLinearIsometryEquiv g).symm u)) :=
            orthConjProj_apply g Q₀ u
        _ = orthToLinearIsometryEquiv g (Q₀.1 (EuclideanSpace.single ⟨0, hd⟩ (1 : ℝ))) := by
            rw [← hg', LinearIsometryEquiv.symm_apply_apply]
        _ = u := by rw [hQ₀e, hg']
    have hx_img : ‖x‖ • u ∈ (orthConjProj g Q₀).1 '' (K : Set (EuclideanSpace ℝ (Fin d))) := by
      refine ⟨x, hx, ?_⟩
      calc (orthConjProj g Q₀).1 x = (orthConjProj g Q₀).1 (‖x‖ • u) := by
            rw [smul_inv_smul₀ (norm_ne_zero_iff.mpr hx0)]
        _ = ‖x‖ • u := by rw [map_smul, hQg_u]
    have hrad : ‖x‖ ≤ Convex.radialFun
        ((orthConjProj g Q₀).1 '' (K : Set (EuclideanSpace ℝ (Fin d)))) u := by
      rw [Convex.radialFun_def]
      exact le_csSup
        (Convex.bddAbove_radialSet (K.isCompact.image (orthConjProj g Q₀).1.continuous) hu_ne)
        ⟨norm_nonneg x, hx_img⟩
    exact hrad.trans (by simpa [hg'] using hle g)

end RadialAveraging

end ConvexBody
