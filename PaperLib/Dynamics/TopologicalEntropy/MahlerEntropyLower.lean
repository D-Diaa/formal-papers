module

public import PaperLib.Dynamics.Algebraic.MahlerEntropy

import PaperLib.Dynamics.TopologicalEntropy.CirculantSpectral
import PaperLib.Dynamics.TopologicalEntropy.CompanionVolume
import PaperLib.Dynamics.TopologicalEntropy.LawtonMahler
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lind–Schmidt–Ward Lower Entropy Bound for Principal Algebraic Subshifts

This module proves the lower bound
$$\log M(f) \le h_{\mathrm{top}}(X_f, \mathbb{Z}^d)$$
for every $d \ge 1$ and every nonzero integer Laurent polynomial
$f \in R_d = \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$, without any megatheorem assumptions.

## Proof outline

1. **One-dimensional finite-window fiber counting and covering lower bound** (`card_cover_1d_ge`):
   for a degree-$r$ polynomial $g \in \mathbb{Z}[t]$ with $r \ge 1$, every fiber of the head
   projection $\pi_{\mathrm{head}} : Y_L(g) \to \mathbb{T}^r$ has at least $|c_r|^{L - r}$
   solutions; integrating the local covering multiplicity against the companion box volume bound
   from `PaperLib.Dynamics.TopologicalEntropy.CompanionVolume` gives
   $M(g)^{L - r} / (2 \sqrt{r} \delta)^r \le |F|$ for every $\delta$-cover $F$ of $Y_L(g)$.
2. **Kronecker embedding and Lawton limit**
   (`log_mahlerMeasure_le_zdTopologicalEntropy_principalSubshift`):
   for non-monomial $g$ with nonnegative support, embedding bi-infinite 1D solutions of the
   stripped Kronecker specialization $\tilde{h}_M$ of $g$ into $X_g$, converting a $(U_0, M)$-cover
   of $X_g$ into a $2\varepsilon$-cover of $Y_{M^d}(\tilde{h}_M)$, and passing to the limit
   $M \to \infty$ via `tendsto_log_mahlerMeasure_kronecker`.

## References

- W. M. Lawton, *A problem of Boyd concerning geometric means of polynomials*, J. Number Theory
  **16** (1983), no. 3, 356–362, DOI: `10.1016/0022-314X(83)90063-X`.
- D. Lind, K. Schmidt, and T. Ward, *Mahler measure and entropy for commuting automorphisms of
  compact groups*, Invent. Math. **101** (1990), no. 3, 593–629, Theorem 3.1,
  DOI: `10.1007/BF01231517`.
- K. Schmidt, *Dynamical Systems of Algebraic Origin*, Progress in Mathematics **128**,
  Birkhäuser, Basel, 1995, Theorem 18.1, ISBN: `978-3-7643-5174-8`.
-/

public section

open Filter Function MeasureTheory Set Topology UniformSpace UnitAddTorus
open scoped BigOperators ENNReal NNReal Matrix Uniformity
open Dynamics

namespace PaperLib.Dynamics.TopologicalEntropy

/-! ### Section 1: 1D Finite-Window Torus Recurrence, Fiber Counting, and Cover Lower Bound -/

section OneDimCovering

private lemma zsmul_unitAddCircle_surjective {c : ℤ} (hc : c ≠ 0) :
    Function.Surjective (fun t : UnitAddCircle ↦ c • t) := fun y ↦ by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
  refine ⟨((r / (c : ℝ)) : UnitAddCircle), ?_⟩
  change c • (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) (r / (c : ℝ))) =
    QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) r
  rw [← map_zsmul, zsmul_eq_mul, mul_div_cancel₀ r (Int.cast_ne_zero.mpr hc)]

private noncomputable def unitLift (t : UnitAddCircle) : ℝ :=
  let r₀ := Quotient.out t
  r₀ - round r₀

private lemma coe_unitLift (t : UnitAddCircle) : (unitLift t : UnitAddCircle) = t := by
  dsimp only [unitLift]
  set r₀ := Quotient.out t
  have h1 : ((r₀ - (round r₀ : ℝ) : ℝ) : UnitAddCircle) = (r₀ : UnitAddCircle) := by
    change QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) (r₀ - (round r₀ : ℝ)) =
      QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) r₀
    rw [map_sub]
    have hz : QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) ((round r₀ : ℤ) : ℝ) = 0 := by
      rw [← mul_one ((round r₀ : ℤ) : ℝ), ← zsmul_eq_mul, map_zsmul]
      have h10 : QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) (1 : ℝ) = 0 :=
        (QuotientAddGroup.eq_zero_iff (1 : ℝ)).mpr (AddSubgroup.mem_zmultiples 1)
      rw [h10, smul_zero]
    rw [hz, sub_zero]
  rw [h1]
  exact Quotient.out_eq t

private lemma abs_unitLift (t : UnitAddCircle) : |unitLift t| = ‖t‖ := by
  dsimp only [unitLift]
  conv_rhs => rw [← Quotient.out_eq t]
  rw [UnitAddCircle.norm_eq]

private lemma extend_recurrence_1d {g : Polynomial ℤ} (hr : 1 ≤ g.natDegree)
    (hg0 : g.coeff 0 ≠ 0) {L : ℕ} (hL : g.natDegree ≤ L)
    (y : Fin L → UnitAddCircle)
    (hy : ∀ j : ℕ, (hj : j + g.natDegree < L) →
      ∑ k : Fin (g.natDegree + 1), g.coeff k.val • y ⟨j + k.val, by omega⟩ = 0) :
    ∃ x : ℤ → UnitAddCircle,
      (∀ j : Fin L, x j.val = y j) ∧
      (∀ n : ℤ, ∑ k : Fin (g.natDegree + 1), g.coeff k.val • x (n + k.val) = 0) := by
  let r := g.natDegree
  have hg_ne : g ≠ 0 := by intro h0; subst h0; simp at hr
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  let fwd : ℕ → UnitAddCircle :=
    WellFounded.fix Nat.lt_wfRel.wf fun m rec ↦
      if hm : m < L then y ⟨m, hm⟩
      else Classical.choose (zsmul_unitAddCircle_surjective hlc_ne
        (-∑ k : Fin r, g.coeff k.val • rec (m - r + k.val)
          (show m - r + k.val < m by have := k.isLt; omega)))
  have hfwd_lt : ∀ m : ℕ, (hm : m < L) → fwd m = y ⟨m, hm⟩ := fun m hm ↦ by
    dsimp only [fwd]; rw [WellFounded.fix_eq]; simp [hm]
  have hfwd_ge : ∀ m : ℕ, L ≤ m →
      g.leadingCoeff • fwd m = -∑ k : Fin r, g.coeff k.val • fwd (m - r + k.val) := fun m hm ↦ by
    dsimp only [fwd]
    conv_lhs => rw [WellFounded.fix_eq]
    have hnot : ¬ (m < L) := by omega
    simp only [hnot, ↓reduceDIte]
    exact Classical.choose_spec (zsmul_unitAddCircle_surjective hlc_ne _)
  have hfwd_rec : ∀ m : ℕ,
      ∑ k : Fin (r + 1), g.coeff k.val • fwd (m + k.val) = 0 := fun m ↦ by
    by_cases hlt : m + r < L
    · rw [← hy m hlt]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hfwd_lt (m + k.val) (by omega)]
    · rw [Fin.sum_univ_castSucc]
      have hge : L ≤ m + r := by omega
      have hstep := hfwd_ge (m + r) hge
      have hlast : g.coeff (Fin.last r).val • fwd (m + (Fin.last r).val) =
          g.leadingCoeff • fwd (m + r) := rfl
      rw [hlast, hstep]
      have hsum_eq : ∑ k : Fin r, g.coeff k.castSucc.val • fwd (m + k.castSucc.val) =
          ∑ k : Fin r, g.coeff k.val • fwd (m + r - r + k.val) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Fin.val_castSucc]
        congr 2; omega
      rw [hsum_eq, add_neg_cancel]
  let bwd : ℕ → UnitAddCircle :=
    WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
      Classical.choose (zsmul_unitAddCircle_surjective hg0
        (-∑ k : Fin r,
          g.coeff (k.val + 1) •
            (if h : k.val + 1 ≤ n then rec (n - (k.val + 1)) (show n - (k.val + 1) < n by omega)
             else fwd (k.val + 1 - n - 1))))
  have hbwd_eq : ∀ n : ℕ,
      g.coeff 0 • bwd n = -∑ k : Fin r,
        g.coeff (k.val + 1) •
          (if k.val + 1 ≤ n then bwd (n - (k.val + 1)) else fwd (k.val + 1 - n - 1)) := fun n ↦ by
    dsimp only [bwd]
    conv_lhs => rw [WellFounded.fix_eq]
    exact Classical.choose_spec (zsmul_unitAddCircle_surjective hg0 _)
  let x : ℤ → UnitAddCircle := fun z ↦
    if 0 ≤ z then fwd z.toNat else bwd (-z - 1).toNat
  refine ⟨x, fun j ↦ ?_, fun n ↦ ?_⟩
  · simp only [x, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast]
    exact hfwd_lt j.val j.isLt
  · by_cases hn : 0 ≤ n
    · have hsum : ∀ k : Fin (r + 1), x (n + k.val) = fwd (n.toNat + k.val) := fun k ↦ by
        simp only [x]
        have hnn : 0 ≤ n + (k.val : ℤ) := by omega
        simp only [hnn, ↓reduceIte]
        congr 1; omega
      rw [Finset.sum_congr rfl fun k _ ↦ by rw [hsum k]]
      exact hfwd_rec n.toNat
    · push Not at hn
      let m : ℕ := (-n - 1).toNat
      have hm_eq : n = -(m : ℤ) - 1 := by omega
      rw [Fin.sum_univ_succ]
      have hx0 : x (n + (0 : Fin (r + 1)).val) = bwd m := by
        simp only [x, Fin.val_zero, Nat.cast_zero, add_zero, not_le.mpr hn, ↓reduceIte, m]
      have hx_pos : ∀ k : Fin r,
          x (n + k.succ.val) =
            if k.val + 1 ≤ m then bwd (m - (k.val + 1)) else fwd (k.val + 1 - m - 1) := fun k ↦ by
        simp only [x, Fin.val_succ]
        by_cases hkm : k.val + 1 ≤ m
        · have hneg : ¬ (0 ≤ n + ((k.val + 1 : ℕ) : ℤ)) := by omega
          simp only [hneg, hkm, ↓reduceIte]
          congr 1; omega
        · have hpos : 0 ≤ n + ((k.val + 1 : ℕ) : ℤ) := by omega
          simp only [hpos, hkm, ↓reduceIte]
          congr 1; omega
      rw [hx0, Fin.val_zero, hbwd_eq m]
      have hrest : ∑ k : Fin r, g.coeff k.succ.val • x (n + k.succ.val) =
          ∑ k : Fin r, g.coeff (k.val + 1) •
            (if k.val + 1 ≤ m then bwd (m - (k.val + 1)) else fwd (k.val + 1 - m - 1)) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [hx_pos k, Fin.val_succ]
      rw [hrest, neg_add_cancel]

private lemma exists_fiber_finset_1d {g : Polynomial ℤ} (hr : 1 ≤ g.natDegree) :
    ∀ (dLen : ℕ) (b : UnitAddTorus (Fin g.natDegree)),
      ∃ Fb : Finset (Fin (g.natDegree + dLen) → UnitAddCircle),
        Fb.card = g.leadingCoeff.natAbs ^ dLen ∧
        ∀ y ∈ Fb,
          (∀ j : ℕ, (hj : j + g.natDegree < g.natDegree + dLen) →
            ∑ k : Fin (g.natDegree + 1), g.coeff k.val • y ⟨j + k.val, by omega⟩ = 0) ∧
          (fun i : Fin g.natDegree ↦ y ⟨i.val, by omega⟩) = b := by
  let r := g.natDegree
  have hg_ne : g ≠ 0 := by intro h0; subst h0; simp at hr
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  let _ : NeZero g.leadingCoeff.natAbs := ⟨Int.natAbs_ne_zero.mpr hlc_ne⟩
  intro dLen
  induction dLen with
  | zero =>
    intro b
    refine ⟨{fun i ↦ b ⟨i.val, by omega⟩}, by simp, fun y hy ↦ ?_⟩
    rw [Finset.mem_singleton.mp hy]
    exact ⟨fun j hj ↦ by omega, by ext i; rfl⟩
  | succ dLen ih =>
    intro b
    obtain ⟨Fb, hFb_card, hFb_spec⟩ := ih b
    let baseNext : (Fin (r + dLen) → UnitAddCircle) → UnitAddCircle := fun y ↦
      Classical.choose (zsmul_unitAddCircle_surjective hlc_ne
        (-∑ k : Fin r, g.coeff k.val • y ⟨dLen + k.val, by omega⟩))
    let ext1 : (Fin (r + dLen) → UnitAddCircle) × ZMod g.leadingCoeff.natAbs →
        (Fin (r + (dLen + 1)) → UnitAddCircle) := fun p i ↦
      if hi : i.val < r + dLen then p.1 ⟨i.val, hi⟩
      else baseNext p.1 + ZMod.toAddCircle p.2
    have hext_inj : Function.Injective ext1 := by
      intro ⟨y₁, a₁⟩ ⟨y₂, a₂⟩ heq
      have hy : y₁ = y₂ := by
        ext i
        have h := congrFun heq ⟨i.val, by omega⟩
        simp only [ext1, i.isLt, ↓reduceDIte] at h
        exact h
      subst hy
      have ha : ZMod.toAddCircle a₁ = ZMod.toAddCircle a₂ := by
        have h := congrFun heq ⟨r + dLen, by omega⟩
        have hnot : ¬ (r + dLen < r + dLen) := lt_irrefl _
        simp only [ext1, hnot, ↓reduceDIte] at h
        exact add_left_cancel h
      exact Prod.ext rfl (ZMod.toAddCircle_injective _ ha)
    let Fb' : Finset (Fin (r + (dLen + 1)) → UnitAddCircle) :=
      (Fb ×ˢ Finset.univ).image ext1
    refine ⟨Fb', ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hext_inj, Finset.card_product, hFb_card,
        Finset.card_univ, ZMod.card, pow_succ]
    · intro y' hy'
      obtain ⟨⟨y, a⟩, hya, rfl⟩ := Finset.mem_image.mp hy'
      have hyFb : y ∈ Fb := (Finset.mem_product.mp hya).1
      obtain ⟨hy_rec, hy_head⟩ := hFb_spec y hyFb
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · by_cases hjd : j < dLen
        · rw [← hy_rec j (by omega)]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hlt : j + k.val < r + dLen := by omega
          simp [ext1, hlt]
        · have hjeq : j = dLen := by omega
          rw [Fin.sum_univ_castSucc]
          have hsum_eq : ∑ k : Fin r, g.coeff k.castSucc.val • ext1 (y, a) ⟨j + k.castSucc.val,
                by omega⟩ =
              ∑ k : Fin r, g.coeff k.val • y ⟨dLen + k.val, by omega⟩ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            dsimp only [ext1]
            split_ifs with hlt
            · simp only [Fin.val_castSucc]
              congr 2; exact Fin.ext (by simp [hjeq])
            · exfalso; simp only [Fin.val_castSucc] at hlt; omega
          have hlast : g.coeff (Fin.last r).val • ext1 (y, a) ⟨j + (Fin.last r).val, by omega⟩ =
              g.leadingCoeff • (baseNext y + ZMod.toAddCircle a) := by
            dsimp only [ext1]
            split_ifs with hlt
            · exfalso; simp only [Fin.val_last] at hlt; omega
            · rfl
          have htors : g.leadingCoeff • (ZMod.toAddCircle a : UnitAddCircle) = 0 := by
            have h := (torusTorsionSubgroupEquivZMod hlc_ne).symm a |>.2
            simpa using h
          have hbase : g.leadingCoeff • baseNext y =
              -∑ k : Fin r, g.coeff k.val • y ⟨dLen + k.val, by omega⟩ :=
            Classical.choose_spec (zsmul_unitAddCircle_surjective hlc_ne _)
          rw [hsum_eq, hlast, smul_add, htors, add_zero, hbase, add_neg_cancel]
      · ext i
        have hlt : i.val < r + dLen := by omega
        simp only [ext1, hlt, ↓reduceDIte]
        exact congrFun hy_head i

private lemma card_cover_1d_ge {g : Polynomial ℤ} (hr : 1 ≤ g.natDegree)
    {L : ℕ} (hL : g.natDegree ≤ L) {δ : ℝ} (hδ : 0 < δ)
    (hδ_small : 4 * δ * (∑ k : Fin (g.natDegree + 1), |(g.coeff k.val : ℝ)|) < 1)
    (F : Finset (Fin L → UnitAddCircle))
    (hF_mem : ∀ y ∈ F, ∀ j : ℕ, (hj : j + g.natDegree < L) →
      ∑ k : Fin (g.natDegree + 1), g.coeff k.val • y ⟨j + k.val, by omega⟩ = 0)
    (hF_cov : ∀ z : Fin L → UnitAddCircle,
      (∀ j : ℕ, (hj : j + g.natDegree < L) →
        ∑ k : Fin (g.natDegree + 1), g.coeff k.val • z ⟨j + k.val, by omega⟩ = 0) →
      ∃ y ∈ F, ∀ j : Fin L, dist (z j) (y j) < δ) :
    ((g.map (Int.castRingHom ℂ)).mahlerMeasure) ^ (L - g.natDegree) /
        (2 * Real.sqrt g.natDegree * δ) ^ g.natDegree ≤ (F.card : ℝ) := by
  classical
  let r := g.natDegree
  have hg_ne : g ≠ 0 := by intro h0; subst h0; simp at hr
  have hlc_ne : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg_ne
  have hlc_ge1 : (1 : ℝ) ≤ |(g.leadingCoeff : ℝ)| := by
    have : 1 ≤ g.leadingCoeff.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hlc_ne)
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact_mod_cast this
  have hL1_ge1 : (1 : ℝ) ≤ ∑ k : Fin (r + 1), |(g.coeff k.val : ℝ)| := by
    have hle := Finset.single_le_sum (f := fun k : Fin (r + 1) ↦ |(g.coeff k.val : ℝ)|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (Fin.last r))
    have hlast : |(g.coeff (Fin.last r).val : ℝ)| = |(g.leadingCoeff : ℝ)| := rfl
    linarith
  have hδ_lt_quarter : δ < 1 / 4 := by nlinarith
  let P : Polynomial ℝ := g.map (Int.castRingHom ℝ) * Polynomial.C ((g.leadingCoeff : ℝ)⁻¹)
  let A : Matrix (Fin r) (Fin r) ℝ := companionMat P
  let roots_u : Multiset ℂ := (P.map (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ 1 < ‖z‖
  let B_L : Set (Fin r → ℝ) := {v : Fin r → ℝ | ∀ m < L, |(A ^ m *ᵥ v) ⟨0, hr⟩| < δ}
  have hBL_open : IsOpen B_L := by
    have hEq : B_L = ⋂ m : Fin L, {v : Fin r → ℝ | |(A ^ m.val *ᵥ v) ⟨0, hr⟩| < δ} := by
      ext v; simp [B_L, Fin.forall_iff]
    rw [hEq]
    refine isOpen_iInter_of_finite fun m ↦ isOpen_lt ?_ continuous_const
    have hcont_mv : Continuous fun v : Fin r → ℝ ↦ (A ^ m.val *ᵥ v) ⟨0, hr⟩ := by
      change Continuous fun v : Fin r → ℝ ↦ ∑ j : Fin r, (A ^ m.val) ⟨0, hr⟩ j * v j
      fun_prop
    exact hcont_mv.abs
  have hBL_sub : B_L ⊆ Set.pi Set.univ fun _ : Fin r ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2) := by
    intro v hv i _
    have hi := hv i.val (lt_of_lt_of_le i.isLt hL)
    have hi0 : (⟨0, hr⟩ : Fin r).val + i.val < r := by simp
    rw [companionMat_pow_mulVec_apply P v i.val ⟨0, hr⟩ hi0] at hi
    simp only [zero_add, abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  -- Key real-lift recurrence lemma for pairs of solutions within distance 2 * δ
  have hlift_rec : ∀ z y : Fin L → UnitAddCircle,
      (∀ j : ℕ, (hj : j + r < L) →
        ∑ k : Fin (r + 1), g.coeff k.val • z ⟨j + k.val, by omega⟩ = 0) →
      (∀ j : ℕ, (hj : j + r < L) →
        ∑ k : Fin (r + 1), g.coeff k.val • y ⟨j + k.val, by omega⟩ = 0) →
      (∀ j : Fin L, dist (z j) (y j) < 2 * δ) →
      let u : Fin L → ℝ := fun j ↦ unitLift (z j - y j)
      let v : Fin r → ℝ := fun i ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hL⟩
      ∀ m : ℕ, (hm : m < L) → (A ^ m *ᵥ v) ⟨0, hr⟩ = u ⟨m, hm⟩ := by
    intro z y hz hy hdist u v
    have hu_small : ∀ j : Fin L, |u j| < 2 * δ := fun j ↦ by
      rw [abs_unitLift, ← dist_eq_norm]; exact hdist j
    have hu_rec : ∀ j : ℕ, (hj : j + r < L) →
        ∑ k : Fin (r + 1), (g.coeff k.val : ℝ) * u ⟨j + k.val, by omega⟩ = 0 := by
      intro j hj
      have hcoe0 : ((∑ k : Fin (r + 1),
            (g.coeff k.val : ℝ) * u ⟨j + k.val, by omega⟩ : ℝ) : UnitAddCircle) = 0 := by
        change QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)) _ = 0
        rw [map_sum]
        have hsum_eq : ∑ k : Fin (r + 1),
            QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
              ((g.coeff k.val : ℝ) * u ⟨j + k.val, by omega⟩) =
            ∑ k : Fin (r + 1),
              (g.coeff k.val • z ⟨j + k.val, by omega⟩ -
                g.coeff k.val • y ⟨j + k.val, by omega⟩) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← zsmul_eq_mul, map_zsmul]
          change g.coeff k.val • (u ⟨j + k.val, _⟩ : UnitAddCircle) = _
          rw [coe_unitLift, smul_sub]
        rw [hsum_eq, Finset.sum_sub_distrib, hz j hj, hy j hj, sub_self]
      have hmem_z : (∑ k : Fin (r + 1),
            (g.coeff k.val : ℝ) * u ⟨j + k.val, by omega⟩) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
        (QuotientAddGroup.eq_zero_iff _).mp hcoe0
      obtain ⟨m, hm⟩ := hmem_z
      dsimp only at hm
      rw [zsmul_eq_mul, mul_one] at hm
      have habs_lt : |∑ k : Fin (r + 1), (g.coeff k.val : ℝ) * u ⟨j + k.val, by omega⟩| < 1 := by
        calc |∑ k : Fin (r + 1), (g.coeff k.val : ℝ) * u ⟨j + k.val, by omega⟩|
            ≤ ∑ k : Fin (r + 1), |(g.coeff k.val : ℝ) * u ⟨j + k.val, by omega⟩| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k : Fin (r + 1), |(g.coeff k.val : ℝ)| * (2 * δ) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left (hu_small ⟨j + k.val, by omega⟩).le (abs_nonneg _)
          _ = 2 * δ * ∑ k : Fin (r + 1), |(g.coeff k.val : ℝ)| := by
              rw [← Finset.sum_mul, mul_comm]
          _ < 1 := by nlinarith
      rw [← hm] at habs_lt
      have hm0 : m = 0 := by
        have h1 : |(m : ℤ)| < 1 := by exact_mod_cast habs_lt
        have h2 := abs_lt.mp h1
        omega
      rw [← hm, hm0, Int.cast_zero]
    have hrec_step : ∀ n : ℕ, (hn : n + r ≤ L) → ∀ i : Fin r,
        (A ^ n *ᵥ v) i = u ⟨n + i.val, by omega⟩ := by
      intro n
      induction n with
      | zero =>
        intro _ i; rw [pow_zero, Matrix.one_mulVec]; simp [v]
      | succ n ih =>
        intro hn i
        rw [pow_succ', ← Matrix.mulVec_mulVec, companionMat_mulVec_apply]
        by_cases hi : i.val + 1 < r
        · simp only [hi, ↓reduceDIte]
          rw [ih (by omega) ⟨i.val + 1, hi⟩]
          congr 1; exact Fin.ext (by dsimp; omega)
        · simp only [hi, ↓reduceDIte]
          have hi_eq : i.val = r - 1 := by omega
          have hsum_P : -∑ j : Fin r, P.coeff j.val * (A ^ n *ᵥ v) j =
              u ⟨n + r, by omega⟩ := by
            have hrec := hu_rec n (by omega)
            rw [Fin.sum_univ_castSucc] at hrec
            have hlc_neR : (g.leadingCoeff : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hlc_ne
            have hcoeff_P : ∀ j : Fin r, P.coeff j.val =
                (g.coeff j.val : ℝ) * (g.leadingCoeff : ℝ)⁻¹ := fun j ↦ by
              simp [P, Polynomial.coeff_mul_C]
            have hsum_fin : ∑ j : Fin r, P.coeff j.val * (A ^ n *ᵥ v) j =
                (∑ k : Fin r, (g.coeff k.castSucc.val : ℝ) * u ⟨n + k.castSucc.val, by omega⟩) *
                  (g.leadingCoeff : ℝ)⁻¹ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcoeff_P j, ih (by omega) j]; simp only [Fin.val_castSucc]; ring
            rw [hsum_fin]
            have hlast : (g.coeff (Fin.last r).val : ℝ) * u ⟨n + (Fin.last r).val, by omega⟩ =
                (g.leadingCoeff : ℝ) * u ⟨n + r, by omega⟩ := rfl
            rw [hlast] at hrec
            have hneg : ∑ k : Fin r,
                  (g.coeff k.castSucc.val : ℝ) * u ⟨n + k.castSucc.val, by omega⟩ =
                -((g.leadingCoeff : ℝ) * u ⟨n + r, by omega⟩) := eq_neg_of_add_eq_zero_left hrec
            rw [hneg, neg_mul, neg_neg, mul_comm (g.leadingCoeff : ℝ), mul_assoc,
              mul_inv_cancel₀ hlc_neR, mul_one]
          rw [hsum_P]
          congr 1; exact Fin.ext (by dsimp; omega)
    intro m hm
    by_cases hmr : m + r ≤ L
    · have h := hrec_step m hmr ⟨0, hr⟩
      simpa using h
    · have hm_ge : L - r ≤ m := by omega
      have hA : A ^ m = A ^ (m - (L - r)) * A ^ (L - r) := by
        rw [← pow_add, Nat.sub_add_cancel hm_ge]
      have hlt0 : (⟨0, hr⟩ : Fin r).val + (m - (L - r)) < r := by simp; omega
      rw [hA, ← Matrix.mulVec_mulVec,
        companionMat_pow_mulVec_apply P _ (m - (L - r)) ⟨0, hr⟩ hlt0,
        hrec_step (L - r) (by omega) ⟨(⟨0, hr⟩ : Fin r).val + (m - (L - r)), hlt0⟩]
      congr 1; exact Fin.ext (by simp; omega)
  -- Torus projection and covering multiplicity
  let q_r : (Fin r → ℝ) → UnitAddTorus (Fin r) := fun v i ↦ (v i : UnitAddCircle)
  let V : Set (UnitAddTorus (Fin r)) := q_r '' B_L
  have hV_open : IsOpen V :=
    (IsOpenQuotientMap.piMap fun _ : Fin r ↦ QuotientAddGroup.isOpenQuotientMap_mk
      (N := AddSubgroup.zmultiples (1 : ℝ))).isOpenMap B_L hBL_open
  have hV_vol : (volume : Measure (UnitAddTorus (Fin r))) V =
      (volume : Measure (Fin r → ℝ)) B_L :=
    volume_mk_image_eq hBL_open hBL_sub
  let head : (Fin L → UnitAddCircle) → UnitAddTorus (Fin r) :=
    fun y i ↦ y ⟨i.val, lt_of_lt_of_le i.isLt hL⟩
  -- Pointwise lower bound: |c_r|^(L-r) ≤ ∑ y ∈ F, 1_{head y + V}(b)
  have hptwise : ∀ b : UnitAddTorus (Fin r),
      ((g.leadingCoeff.natAbs : ℝ) ^ (L - r)) ≤
        ∑ y ∈ F, ((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b := by
    intro b
    let dLen := L - r
    obtain ⟨Fb0, hFb0_card, hFb0_spec⟩ := exists_fiber_finset_1d hr dLen b
    let castFin : (Fin (r + dLen) → UnitAddCircle) → (Fin L → UnitAddCircle) :=
      fun y i ↦ y ⟨i.val, by omega⟩
    have hcast_inj : Function.Injective castFin := fun y₁ y₂ heq ↦ by
      ext i
      have h := congrFun heq ⟨i.val, by omega⟩
      simpa [castFin] using h
    let Fb : Finset (Fin L → UnitAddCircle) := Fb0.image castFin
    have hFb_card : Fb.card = g.leadingCoeff.natAbs ^ (L - r) := by
      rw [Finset.card_image_of_injective _ hcast_inj, hFb0_card]
    have hFb_rec : ∀ z ∈ Fb,
        (∀ j : ℕ, (hj : j + r < L) →
          ∑ k : Fin (r + 1), g.coeff k.val • z ⟨j + k.val, by omega⟩ = 0) ∧
        head z = b := by
      intro z hz
      obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hrec0, hhead0⟩ := hFb0_spec z0 hz0
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · simpa [castFin] using hrec0 j (by omega)
      · exact hhead0
    let hit : Finset (Fin L → UnitAddCircle) :=
      F.filter fun y ↦ b ∈ (fun x ↦ head y + x) '' V
    have hsum_hit : (∑ y ∈ F,
        ((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b) =
        (hit.card : ℝ) := by
      simp only [hit, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hb : b ∈ (fun x ↦ head y + x) '' V <;> simp [Set.indicator]
    rw [hsum_hit, ← Nat.cast_pow, ← hFb_card]
    norm_cast
    let pickY : (Fin L → UnitAddCircle) → (Fin L → UnitAddCircle) := fun z ↦
      if hz : z ∈ Fb then Classical.choose (hF_cov z (hFb_rec z hz).1) else 0
    refine Finset.card_le_card_of_injOn pickY ?_ ?_
    · intro z hz
      have hz' : z ∈ Fb := Finset.mem_coe.mp hz
      let y := Classical.choose (hF_cov z (hFb_rec z hz').1)
      have hy_spec := Classical.choose_spec (hF_cov z (hFb_rec z hz').1)
      have hdist2 : ∀ j : Fin L, dist (z j) (y j) < 2 * δ := fun j ↦ by
        linarith [hy_spec.2 j]
      let u : Fin L → ℝ := fun j ↦ unitLift (z j - y j)
      let v : Fin r → ℝ := fun i ↦ u ⟨i.val, lt_of_lt_of_le i.isLt hL⟩
      have hv_BL : v ∈ B_L := fun m hm ↦ by
        rw [hlift_rec z y (hFb_rec z hz').1 (hF_mem y hy_spec.1) hdist2 m hm, abs_unitLift,
          ← dist_eq_norm]
        exact hy_spec.2 ⟨m, hm⟩
      have hhead_eq : head y + q_r v = b := by
        rw [← (hFb_rec z hz').2]
        ext i
        simp only [Pi.add_apply, head, q_r, v, u, coe_unitLift, add_sub_cancel]
      have hmem : y ∈ hit := Finset.mem_filter.mpr
        ⟨hy_spec.1, ⟨q_r v, ⟨v, hv_BL, rfl⟩, hhead_eq⟩⟩
      exact Finset.mem_coe.mpr (by simpa only [pickY, hz', ↓reduceDIte] using hmem)
    · intro z₁ hz₁ z₂ hz₂ heq
      have hz₁' : z₁ ∈ Fb := Finset.mem_coe.mp hz₁
      have hz₂' : z₂ ∈ Fb := Finset.mem_coe.mp hz₂
      simp only [pickY, hz₁', hz₂', ↓reduceDIte] at heq
      let y := Classical.choose (hF_cov z₁ (hFb_rec z₁ hz₁').1)
      have hy₁ := (Classical.choose_spec (hF_cov z₁ (hFb_rec z₁ hz₁').1)).2
      have hy₂ := (Classical.choose_spec (hF_cov z₂ (hFb_rec z₂ hz₂').1)).2
      have hdist12 : ∀ j : Fin L, dist (z₁ j) (z₂ j) < 2 * δ := fun j ↦ by
        have h1 := hy₁ j
        have h2 := hy₂ j
        rw [← heq] at h2
        linarith [dist_triangle (z₁ j) (y j) (z₂ j), dist_comm (y j) (z₂ j)]
      have hrec12 := hlift_rec z₁ z₂ (hFb_rec z₁ hz₁').1 (hFb_rec z₂ hz₂').1 hdist12
      have hv0 : (fun i : Fin r ↦ unitLift (z₁ ⟨i.val, lt_of_lt_of_le i.isLt hL⟩ -
          z₂ ⟨i.val, lt_of_lt_of_le i.isLt hL⟩)) = 0 := by
        ext i
        have hi : z₁ ⟨i.val, lt_of_lt_of_le i.isLt hL⟩ = z₂ ⟨i.val, lt_of_lt_of_le i.isLt hL⟩ :=
          congrFun ((hFb_rec z₁ hz₁').2.trans (hFb_rec z₂ hz₂').2.symm) i
        rw [hi, sub_self]
        have hnorm0 : |unitLift (0 : UnitAddCircle)| = 0 := by rw [abs_unitLift, norm_zero]
        exact abs_eq_zero.mp hnorm0
      ext j
      have hm := hrec12 j.val j.isLt
      rw [hv0, Matrix.mulVec_zero, Pi.zero_apply] at hm
      have hm' : unitLift (z₁ j - z₂ j) = 0 := hm.symm
      have hsub0 : z₁ j - z₂ j = 0 := by
        rw [← coe_unitLift (z₁ j - z₂ j), hm']; rfl
      exact sub_eq_zero.mp hsub0
  -- Integrate the pointwise lower bound over UnitAddTorus (Fin r)
  have hint_term : ∀ y ∈ F,
      Integrable (((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ))
        (volume : Measure (UnitAddTorus (Fin r))) := fun y _ ↦
    (integrable_const (1 : ℝ)).indicator
      ((Homeomorph.addLeft (head y)).isOpenMap V hV_open).measurableSet
  have hint_sum_and_eq :
      Integrable (fun b : UnitAddTorus (Fin r) ↦
        ∑ y ∈ F, ((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b)
        (volume : Measure (UnitAddTorus (Fin r))) ∧
      (∫ b : UnitAddTorus (Fin r),
        ∑ y ∈ F, ((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b) =
        ∑ y ∈ F, ∫ b : UnitAddTorus (Fin r),
          ((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b := by
    have haux : ∀ S : Finset (Fin L → UnitAddCircle),
        (∀ y ∈ S, Integrable (((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ))
          (volume : Measure (UnitAddTorus (Fin r)))) →
        Integrable (fun b : UnitAddTorus (Fin r) ↦
          ∑ y ∈ S, ((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b)
          (volume : Measure (UnitAddTorus (Fin r))) ∧
        (∫ b : UnitAddTorus (Fin r),
          ∑ y ∈ S, ((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b) =
          ∑ y ∈ S, ∫ b : UnitAddTorus (Fin r),
            ((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b := fun S hS ↦ by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have ih' := ih fun x hx ↦ hS x (Finset.mem_insert_of_mem hx)
        have ha_int := hS a (Finset.mem_insert_self a s)
        have h1 : (fun b : UnitAddTorus (Fin r) ↦
            ∑ x ∈ insert a s,
              ((fun w ↦ head x + w) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b) =
            fun b ↦ ((fun w ↦ head a + w) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b +
              ∑ x ∈ s, ((fun w ↦ head x + w) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b := by
          ext b; exact Finset.sum_insert ha
        refine ⟨by rw [h1]; exact ha_int.add ih'.1, ?_⟩
        rw [h1, integral_add ha_int ih'.1, ih'.2, Finset.sum_insert ha]
    exact haux F hint_term
  have hmono := integral_mono (integrable_const _) hint_sum_and_eq.1 hptwise
  have huniv : (volume : Measure (UnitAddTorus (Fin r))) Set.univ = 1 := by
    have hpi : (Set.univ : Set (UnitAddTorus (Fin r))) =
        Set.pi Set.univ fun _ : Fin r ↦ (Set.univ : Set UnitAddCircle) := by ext x; simp
    rw [hpi, volume_pi_pi]; simp
  rw [integral_const, Measure.real, huniv, ENNReal.toReal_one, one_smul,
    hint_sum_and_eq.2] at hmono
  have heach : ∀ y ∈ F,
      ∫ b : UnitAddTorus (Fin r),
        ((fun x ↦ head y + x) '' V).indicator (1 : UnitAddTorus (Fin r) → ℝ) b =
        ((volume : Measure (Fin r → ℝ)) B_L).toReal := fun y _ ↦ by
    have hopen_y : IsOpen ((fun x ↦ head y + x) '' V) :=
      (Homeomorph.addLeft (head y)).isOpenMap V hV_open
    rw [integral_indicator_one hopen_y.measurableSet, Measure.real]
    have hpre : (fun x ↦ head y + x) '' V = (fun x ↦ -head y + x) ⁻¹' V := by
      ext x
      constructor
      · rintro ⟨w, hw, rfl⟩; simpa [Set.mem_preimage] using hw
      · intro hx; exact ⟨-head y + x, hx, by simp⟩
    rw [hpre, MeasureTheory.measure_preimage_add, hV_vol]
  simp_rw [Finset.sum_congr rfl heach, Finset.sum_const, nsmul_eq_mul] at hmono
  -- Combine with volume_companion_box_le and mahlerMeasure_int_eq
  have hprod_pos : 0 < (roots_u.map norm).prod := by
    refine Multiset.prod_pos fun x hx ↦ ?_
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    exact lt_trans zero_lt_one (Multiset.mem_filter.mp hz).2
  have hvol_le := volume_companion_box_le hr hL hδ
  have hvol_real_le : ((volume : Measure (Fin r → ℝ)) B_L).toReal ≤
      (2 * Real.sqrt r * δ) ^ r / ((roots_u.map norm).prod) ^ (L - r) := by
    have hne_top : ENNReal.ofReal ((2 * Real.sqrt r * δ) ^ r /
        ((roots_u.map norm).prod) ^ (L - r)) ≠ ⊤ := ENNReal.ofReal_ne_top
    have htoReal := ENNReal.toReal_mono hne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at htoReal
  have hden_pos : 0 < (2 * Real.sqrt r * δ) ^ r := by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    positivity
  have hstep : (g.leadingCoeff.natAbs : ℝ) ^ (L - r) ≤
      (F.card : ℝ) * ((2 * Real.sqrt r * δ) ^ r / ((roots_u.map norm).prod) ^ (L - r)) :=
    hmono.trans (mul_le_mul_of_nonneg_left hvol_real_le (Nat.cast_nonneg _))
  rw [mahlerMeasure_int_eq_leadingCoeff_mul_prod_unstable hg_ne, mul_pow,
    div_le_iff₀ hden_pos]
  have hmul := mul_le_mul_of_nonneg_right hstep (pow_nonneg hprod_pos.le (L - r))
  have hrhs : (F.card : ℝ) * ((2 * Real.sqrt r * δ) ^ r / ((roots_u.map norm).prod) ^ (L - r)) *
      ((roots_u.map norm).prod) ^ (L - r) = (F.card : ℝ) * (2 * Real.sqrt r * δ) ^ r := by
    field_simp [(pow_pos hprod_pos (L - r)).ne']
  linarith

end OneDimCovering

/-! ### Section 2: Kronecker Embedding and Main Lower Entropy Bound -/

section EntropyLowerBound

private lemma one_le_multiset_prod_real (s : Multiset ℝ) (hs : ∀ x ∈ s, 1 ≤ x) :
    1 ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact one_le_mul_of_one_le_of_one_le (hs a (Multiset.mem_cons_self a s))
      (ih fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx))

private lemma mahlerMeasure_X_pow_mul (a : ℕ) (q : Polynomial ℂ) :
    (Polynomial.X ^ a * q).mahlerMeasure = q.mahlerMeasure := by
  rw [Polynomial.mahlerMeasure_mul]
  have hXa : (Polynomial.X ^ a : Polynomial ℂ).mahlerMeasure = 1 := by
    rw [Polynomial.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
    have hlc : (Polynomial.X ^ a : Polynomial ℂ).leadingCoeff = 1 :=
      (Polynomial.monic_X_pow a).leadingCoeff
    have hprod : ((Polynomial.X ^ a : Polynomial ℂ).roots.map fun z ↦ max 1 ‖z‖).prod = 1 := by
      refine Multiset.prod_eq_one fun x hx ↦ ?_
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
      have hz0 : z = 0 := by
        have h := (Polynomial.mem_roots (Polynomial.monic_X_pow a).ne_zero).mp hz
        rw [Polynomial.IsRoot, Polynomial.eval_pow, Polynomial.eval_X] at h
        exact eq_zero_of_pow_eq_zero h
      simp [hz0]
    rw [hlc, hprod]
    simp
  rw [hXa, one_mul]

private lemma baseM_digits_kronecker {d M : ℕ} (hM : 1 ≤ M) (t : ℕ) (ht : t < M ^ d) :
    let γ : Fin d → ℤ := fun i ↦ (((t / M ^ i.val) % M : ℕ) : ℤ)
    γ ∈ zdCube d M ∧ kroneckerNat d M γ = t := by
  intro γ
  refine ⟨mem_zdCube.mpr fun i ↦ ⟨Nat.cast_nonneg _, ?_⟩, ?_⟩
  · dsimp only [γ]
    exact_mod_cast Nat.mod_lt (t / M ^ i.val) (by omega)
  · rw [kroneckerNat_eq]
    have haux : ∀ k : ℕ, k ≤ d →
        ∑ i : Fin k, ((t / M ^ i.val) % M) * M ^ i.val = t % M ^ k := by
      intro k
      induction k with
      | zero => intro _; simp [Nat.mod_one]
      | succ k ih =>
        intro hk
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (by omega)]
        have h1 : t % M ^ (k + 1) = t % M ^ k + ((t / M ^ k) % M) * M ^ k := by
          have hdiv := Nat.div_add_mod (t / M ^ k) M
          have hdiv2 := Nat.div_add_mod t (M ^ k)
          have hpow : M ^ (k + 1) = M ^ k * M := pow_succ M k
          have hmod1 : (t / M ^ k % M) * M ^ k + t % M ^ k < M ^ (k + 1) := by
            have ha : t / M ^ k % M + 1 ≤ M := Nat.mod_lt _ (by omega)
            have hb : t % M ^ k < M ^ k := Nat.mod_lt _ (pow_pos (by omega) k)
            rw [hpow]
            calc (t / M ^ k % M) * M ^ k + t % M ^ k
                < (t / M ^ k % M) * M ^ k + M ^ k := Nat.add_lt_add_left hb _
              _ = (t / M ^ k % M + 1) * M ^ k := by ring
              _ ≤ M * M ^ k := Nat.mul_le_mul_right _ ha
              _ = M ^ k * M := mul_comm _ _
          have hdecomp : t = M ^ (k + 1) * (t / M ^ k / M) +
              ((t / M ^ k % M) * M ^ k + t % M ^ k) := by
            rw [hpow]
            calc t = M ^ k * (t / M ^ k) + t % M ^ k := hdiv2.symm
              _ = M ^ k * (M * (t / M ^ k / M) + t / M ^ k % M) + t % M ^ k := by rw [hdiv]
              _ = M ^ k * M * (t / M ^ k / M) + ((t / M ^ k % M) * M ^ k + t % M ^ k) := by ring
          conv_lhs => rw [hdecomp, Nat.mul_add_mod, Nat.mod_eq_of_lt hmod1]
          ring
        rw [h1]
    have hsum : ∑ i : Fin d, (γ i).toNat * M ^ i.val =
        ∑ i : Fin d, ((t / M ^ i.val) % M) * M ^ i.val := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [γ]; rw [Int.toNat_natCast]
    rw [hsum, haux d le_rfl, Nat.mod_eq_of_lt ht]

/-- **Lind–Schmidt–Ward lower entropy bound** (unconditional under standard Lean axioms):
for every $d \ge 1$ and every nonzero integer Laurent polynomial
$f \in \mathbb{Z}[u_1^{\pm 1}, \dots, u_d^{\pm 1}]$,
$$\log M(f) \le h_{\mathrm{top}}(X_f, \mathbb{Z}^d).$$ -/
theorem log_mahlerMeasure_le_zdTopologicalEntropy_principalSubshift
    {d : ℕ} (hd : 1 ≤ d) {f : LaurentPolynomialZ d} (hf : f ≠ 0) :
    (Real.log (LaurentPolynomialZ.mahlerMeasure f) : EReal) ≤
      zdTopologicalEntropy d (PrincipalSubshift d f) := by
  classical
  -- Step 1: Shift f by a monomial so support lies in ℕ^d
  obtain ⟨k, hsupp⟩ := exists_nonneg_shift f
  let g : LaurentPolynomialZ d := LaurentPolynomialZ.uMonomial d k * f
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hf
    refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
    have hm := congrArg (fun p : LaurentPolynomialZ d ↦ p.coeff (m + k)) h0
    rw [coeff_uMonomial_mul, add_sub_cancel_right] at hm
    simpa using hm
  have hEnt_eq : zdTopologicalEntropy d (PrincipalSubshift d g) =
      zdTopologicalEntropy d (PrincipalSubshift d f) :=
    zdTopologicalEntropy_principalSubshift_uMonomial_mul k f
  have hM_eq : LaurentPolynomialZ.mahlerMeasure g = LaurentPolynomialZ.mahlerMeasure f :=
    LaurentPolynomialZ.mahlerMeasure_uMonomial_mul k f
  rw [← hEnt_eq, ← hM_eq]
  -- Step 2: Handle monomial case (support.card ≤ 1) directly
  by_cases hcard1 : g.coeff.support.card ≤ 1
  · obtain ⟨m₀, hm₀⟩ := Finsupp.support_nonempty_iff.mpr
      fun h0 ↦ hg_ne (AddMonoidAlgebra.coeff_eq_zero.mp h0)
    have hsupp_eq : g.coeff.support = {m₀} := by
      refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hm₀, fun m hm ↦ ?_⟩
      by_contra hne
      have h2 : 2 ≤ g.coeff.support.card := by
        have hsub : ({m₀, m} : Finset _) ⊆ g.coeff.support := by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hm₀
          · rw [Finset.mem_singleton.mp hx']; exact hm
        have hcard2 : ({m₀, m} : Finset _).card = 2 := by
          rw [Finset.card_pair (Ne.symm hne)]
        exact hcard2 ▸ Finset.card_le_card hsub
      omega
    have hg_mono : g = LaurentPolynomialZ.monomialZ d m₀ (g.coeff m₀) := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun m ↦ ?_)
      rw [LaurentPolynomialZ.monomialZ_def, AddMonoidAlgebra.coeff_single]
      by_cases hm : m = m₀
      · subst hm; simp
      · have hnot : m ∉ g.coeff.support := by rw [hsupp_eq]; simp [hm]
        simp [Ne.symm hm, Finsupp.notMem_support_iff.mp hnot]
    have hc_ne : g.coeff m₀ ≠ 0 := Finsupp.mem_support_iff.mp hm₀
    rw [hg_mono, zdTopologicalEntropy_principalSubshift_monomialZ d hc_ne m₀]
  -- Step 3: Non-monomial case (2 ≤ g.coeff.support.card)
  push Not at hcard1
  let D : ℕ := g.coeff.support.sup fun m ↦ Finset.univ.sup fun i : Fin d ↦ (m i).toNat
  have hD : ∀ m ∈ g.coeff.support, ∀ i : Fin d, (m i).toNat ≤ D := fun m hm i ↦
    le_trans (Finset.le_sup (f := fun i : Fin d ↦ (m i).toNat) (Finset.mem_univ i))
      (Finset.le_sup (f := fun m ↦ Finset.univ.sup fun i : Fin d ↦ (m i).toNat) hm)
  let L1 : ℝ := ∑ m ∈ g.coeff.support, |(g.coeff m : ℝ)|
  have hL1_nn : 0 ≤ L1 := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let ε : ℝ := 1 / (8 * (L1 + 1))
  have hε_pos : 0 < ε := by positivity
  -- Entourage U₀ = {(x, y) | dist (x 1) (y 1) < ε}
  let U₀ : Set (PrincipalSubshift d g × PrincipalSubshift d g) :=
    {p | dist (p.1.1 1) (p.2.1 1) < ε}
  have hU₀_mem : U₀ ∈ 𝓤 (PrincipalSubshift d g) := by
    let ev1 : PrincipalSubshift d g → UnitAddCircle := fun x ↦ x.1 1
    have hev1_uc : UniformContinuous ev1 :=
      (uniformContinuous_pi.mp uniformContinuous_id 1).comp uniformContinuous_subtype_val
    exact hev1_uc (Metric.dist_mem_uniformity hε_pos)
  refine le_trans ?_ (le_biSup (zdCoverEntropyEntourage d (PrincipalSubshift d g)) hU₀_mem)
  -- For large M, relate zdCoverMincard d X_g U₀ M to 1D Kronecker polynomial h_M
  let M₀ : ℕ := max (max (D + 1) 2) (d * D + 1)
  have hM_bound : ∀ M : ℕ, M₀ ≤ M →
      (((kroneckerPoly d g M).map (Int.castRingHom ℂ)).mahlerMeasure) ^
            (M ^ d - d * D * M ^ (d - 1)) /
          (max 1 (4 * Real.sqrt (d * D * M ^ (d - 1) : ℕ) * ε)) ^ (d * D * M ^ (d - 1)) ≤
        ((zdCoverMincard d (PrincipalSubshift d g) U₀ M : ℝ≥0∞).toReal) ∨
      zdCoverMincard d (PrincipalSubshift d g) U₀ M = ⊤ := by
    intro M hM
    by_cases htop : zdCoverMincard d (PrincipalSubshift d g) U₀ M = ⊤
    · exact Or.inr htop
    left
    have hM_pos : 0 < M := by omega
    have hM_D : D < M := by omega
    have hM_dD : d * D < M := by omega
    let L : ℕ := M ^ d
    let R_bd : ℕ := d * D * M ^ (d - 1)
    have hR_lt_L : R_bd < L := by
      have hpow : M ^ d = M * M ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      rw [show L = M * M ^ (d - 1) from hpow]
      exact Nat.mul_lt_mul_of_pos_right hM_dD (pow_pos hM_pos _)
    -- Properties of Kronecker polynomial h_M
    let h_M : Polynomial ℤ := kroneckerPoly d g M
    have hinj : Set.InjOn (kroneckerNat d M) (g.coeff.support : Set (Fin d → ℤ)) :=
      fun m₁ hm₁ m₂ hm₂ heq ↦ kroneckerNat_inj_on_box hM_pos
        (fun i ↦ ⟨hsupp m₁ hm₁ i, lt_of_le_of_lt (hD m₁ hm₁ i) hM_D⟩)
        (fun i ↦ ⟨hsupp m₂ hm₂ i, lt_of_le_of_lt (hD m₂ hm₂ i) hM_D⟩) heq
    have hcoeff_hM : ∀ m ∈ g.coeff.support, h_M.coeff (kroneckerNat d M m) = g.coeff m := by
      intro m hm
      rw [show h_M = kroneckerPoly d g M from rfl, kroneckerPoly_eq, Finsupp.sum,
        coeff_finset_sum]
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' hm' hm'ne
        have hne : kroneckerNat d M m' ≠ kroneckerNat d M m :=
          fun heq ↦ hm'ne (hinj hm' hm heq)
        simp [Polynomial.coeff_monomial, hne]
      · intro hnot; exact absurd hm hnot
    have hsupp_hM : h_M.support = g.coeff.support.image (kroneckerNat d M) := by
      ext k
      simp only [Polynomial.mem_support_iff, Finset.mem_image]
      constructor
      · intro hk
        rw [show h_M = kroneckerPoly d g M from rfl, kroneckerPoly_eq, Finsupp.sum,
          coeff_finset_sum] at hk
        obtain ⟨m, hm, hmne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        have hkeq : kroneckerNat d M m = k := by
          by_contra hne; exact hmne (by simp [Polynomial.coeff_monomial, hne])
        exact ⟨m, hm, hkeq⟩
      · rintro ⟨m, hm, rfl⟩
        rw [hcoeff_hM m hm]
        exact Finsupp.mem_support_iff.mp hm
    have hsupp_hM_card : 2 ≤ h_M.support.card := by
      rw [hsupp_hM, Finset.card_image_of_injOn hinj]; exact hcard1
    have hsupp_hM_ne : h_M.support.Nonempty := Finset.card_pos.mp (by omega)
    let a_M : ℕ := h_M.support.min' hsupp_hM_ne
    have ha_le : ∀ k ∈ h_M.support, a_M ≤ k := fun k hk ↦ Finset.min'_le _ k hk
    -- Strip X ^ a_M to obtain hTilde with nonzero constant term and 1 ≤ natDegree ≤ R_bd
    let hTilde : Polynomial ℤ :=
      ∑ k ∈ h_M.support, Polynomial.monomial (k - a_M) (h_M.coeff k)
    have hTilde_coeff : ∀ j : ℕ, hTilde.coeff j = h_M.coeff (j + a_M) := fun j ↦ by
      simp only [hTilde, coeff_finset_sum, Polynomial.coeff_monomial]
      by_cases hmem : j + a_M ∈ h_M.support
      · rw [Finset.sum_eq_single (j + a_M)]
        · simp
        · intro k hk hkne
          have hne : k - a_M ≠ j := by have := ha_le k hk; omega
          simp [hne]
        · intro hnot; exact absurd hmem hnot
      · rw [Polynomial.notMem_support_iff.mp hmem]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hne : k - a_M ≠ j := by
          intro heq
          have := ha_le k hk
          exact hmem (by rwa [show j + a_M = k by omega])
        simp [hne]
    have hM_eq_Xpow : h_M = Polynomial.X ^ a_M * hTilde := by
      ext k
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs with h
      · rw [hTilde_coeff, Nat.sub_add_cancel h]
      · exact Polynomial.notMem_support_iff.mp fun hk ↦ h (ha_le k hk)
    have hTilde_c0 : hTilde.coeff 0 ≠ 0 := by
      rw [hTilde_coeff, zero_add]
      exact Polynomial.mem_support_iff.mp (Finset.min'_mem _ hsupp_hM_ne)
    have hTilde_deg_pos : 1 ≤ hTilde.natDegree := by
      have hmax_mem := Finset.max'_mem h_M.support hsupp_hM_ne
      have hlt : a_M < h_M.support.max' hsupp_hM_ne := by
        by_contra hge; push Not at hge
        have hsub : h_M.support ⊆ {a_M} := fun k hk ↦ by
          have h1 := ha_le k hk
          have h2 := Finset.le_max' h_M.support k hk
          exact Finset.mem_singleton.mpr (by omega)
        have hcard_le1 : h_M.support.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
        omega
      have hmem_t : h_M.support.max' hsupp_hM_ne - a_M ∈ hTilde.support := by
        rw [Polynomial.mem_support_iff, hTilde_coeff, Nat.sub_add_cancel hlt.le]
        exact Polynomial.mem_support_iff.mp hmax_mem
      have hle_deg := Polynomial.le_natDegree_of_mem_supp _ hmem_t
      omega
    have hTilde_deg_le : hTilde.natDegree ≤ R_bd := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [hTilde_coeff]
      by_contra hne
      have hmem : k + a_M ∈ h_M.support := Polynomial.mem_support_iff.mpr hne
      rw [hsupp_hM] at hmem
      obtain ⟨m, hm, hm_eq⟩ := Finset.mem_image.mp hmem
      have hkr_le : kroneckerNat d M m ≤ R_bd := by
        rw [kroneckerNat_eq]
        calc ∑ i : Fin d, (m i).toNat * M ^ i.val
            ≤ ∑ _i : Fin d, D * M ^ (d - 1) := Finset.sum_le_sum fun i _ ↦
              Nat.mul_le_mul (hD m hm i) (Nat.pow_le_pow_right hM_pos (by omega))
          _ = R_bd := by simp [R_bd, mul_assoc]
      omega
    have hTilde_L1 : ∑ k : Fin (hTilde.natDegree + 1), |(hTilde.coeff k.val : ℝ)| = L1 := by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ |(hTilde.coeff k : ℝ)|)]
      have h1 : ∑ k ∈ Finset.range (hTilde.natDegree + 1), |(hTilde.coeff k : ℝ)| =
          ∑ k ∈ hTilde.support, |(hTilde.coeff k : ℝ)| := by
        symm
        refine Finset.sum_subset (fun k hk ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))) fun k _ hk ↦ ?_
        simp [Polynomial.notMem_support_iff.mp hk]
      have h2 : ∑ k ∈ hTilde.support, |(hTilde.coeff k : ℝ)| =
          ∑ k ∈ h_M.support, |(h_M.coeff k : ℝ)| := by
        refine Finset.sum_bij (fun k _ ↦ k + a_M) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Polynomial.mem_support_iff] at hk ⊢
          rwa [hTilde_coeff] at hk
        · intro k₁ _ k₂ _ heq; omega
        · intro k hk
          refine ⟨k - a_M, ?_, Nat.sub_add_cancel (ha_le k hk)⟩
          rw [Polynomial.mem_support_iff, hTilde_coeff, Nat.sub_add_cancel (ha_le k hk)]
          exact Polynomial.mem_support_iff.mp hk
        · intro k _; rw [hTilde_coeff]
      rw [h1, h2, hsupp_hM, Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [hcoeff_hM m hm]
    have hTilde_M_eq : (hTilde.map (Int.castRingHom ℂ)).mahlerMeasure =
        (h_M.map (Int.castRingHom ℂ)).mahlerMeasure := by
      conv_rhs => rw [hM_eq_Xpow, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      exact (mahlerMeasure_X_pow_mul a_M _).symm
    -- Show any (U₀, M)-cover F₀ of PrincipalSubshift d g satisfies the lower bound
    have hcov_bound : ∀ F₀ : Finset (PrincipalSubshift d g),
        IsZdDynCoverOf d U₀ M Set.univ F₀ →
        ((h_M.map (Int.castRingHom ℂ)).mahlerMeasure) ^ (L - R_bd) /
            (max 1 (4 * Real.sqrt (R_bd : ℝ) * ε)) ^ R_bd ≤ (F₀.card : ℝ) := by
      intro F₀ hF₀
      let r_M := hTilde.natDegree
      let Y_L : Set (Fin L → UnitAddCircle) :=
        {y | ∀ j : ℕ, (hj : j + r_M < L) →
          ∑ k : Fin (r_M + 1), hTilde.coeff k.val • y ⟨j + k.val, by omega⟩ = 0}
      have hex_embed : ∀ y ∈ Y_L, ∃ Φy : PrincipalSubshift d g,
          ∀ t : ℕ, (ht : t < L) →
            let γ : Fin d → ℤ := fun i ↦ (((t / M ^ i.val) % M : ℕ) : ℤ)
            (Multiplicative.ofAdd γ • Φy).1 1 = y ⟨L - 1 - t, by omega⟩ := by
        intro y hy
        obtain ⟨x, hx_eq, hx_rec⟩ := extend_recurrence_1d hTilde_deg_pos hTilde_c0
          (le_of_lt (lt_of_le_of_lt hTilde_deg_le hR_lt_L)) y hy
        let Φfun : ShiftSpace (Multiplicative (Fin d → ℤ)) UnitAddCircle :=
          fun γ ↦ x (kroneckerInt d M (Multiplicative.toAdd γ) + (L - 1 : ℤ))
        have hΦ_mem : Φfun ∈ PrincipalSubgroup d g := by
          rw [mem_principalSubgroup_iff]
          intro n
          rw [principalEval_def, Finsupp.sum]
          have hlin : ∀ m ∈ g.coeff.support,
              kroneckerInt d M (n + m) = kroneckerInt d M n + (kroneckerNat d M m : ℤ) := by
            intro m hm
            rw [kroneckerInt_eq, kroneckerInt_eq, kroneckerNat_eq, Nat.cast_sum,
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hmi : ((m i).toNat : ℤ) = m i := Int.toNat_of_nonneg (hsupp m hm i)
            simp only [Pi.add_apply, Nat.cast_mul, Nat.cast_pow, hmi]; ring
          have hsum1 : ∑ m ∈ g.coeff.support, g.coeff m • Φfun (Multiplicative.ofAdd (n + m)) =
              ∑ k ∈ h_M.support, h_M.coeff k •
                x (kroneckerInt d M n + (L - 1 : ℤ) + (k : ℤ)) := by
            rw [hsupp_hM, Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [hcoeff_hM m hm]
            simp only [Φfun, toAdd_ofAdd, hlin m hm]
            congr 2; ring
          have hsum2 : ∑ k ∈ h_M.support, h_M.coeff k •
                x (kroneckerInt d M n + (L - 1 : ℤ) + (k : ℤ)) =
              ∑ j : Fin (r_M + 1), hTilde.coeff j.val •
                x ((kroneckerInt d M n + (L - 1 : ℤ) + (a_M : ℤ)) + (j.val : ℤ)) := by
            symm
            rw [Fin.sum_univ_eq_sum_range (fun j ↦ hTilde.coeff j •
              x ((kroneckerInt d M n + (L - 1 : ℤ) + (a_M : ℤ)) + (j : ℤ)))]
            have hsub : ∑ j ∈ Finset.range (r_M + 1), hTilde.coeff j •
                  x ((kroneckerInt d M n + (L - 1 : ℤ) + (a_M : ℤ)) + (j : ℤ)) =
                ∑ j ∈ hTilde.support, hTilde.coeff j •
                  x ((kroneckerInt d M n + (L - 1 : ℤ) + (a_M : ℤ)) + (j : ℤ)) := by
              symm
              refine Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr
                (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp j hj))) fun j _ hj ↦ ?_
              simp [Polynomial.notMem_support_iff.mp hj]
            rw [hsub]
            refine Finset.sum_bij (fun j _ ↦ j + a_M) ?_ ?_ ?_ ?_
            · intro j hj
              rw [Polynomial.mem_support_iff] at hj ⊢; rwa [hTilde_coeff] at hj
            · intro j₁ _ j₂ _ heq; omega
            · intro k hk
              refine ⟨k - a_M, ?_, Nat.sub_add_cancel (ha_le k hk)⟩
              rw [Polynomial.mem_support_iff, hTilde_coeff, Nat.sub_add_cancel (ha_le k hk)]
              exact Polynomial.mem_support_iff.mp hk
            · intro j _
              rw [hTilde_coeff]
              congr 2; push_cast; ring
          rw [hsum1, hsum2]
          exact hx_rec (kroneckerInt d M n + (L - 1 : ℤ) + (a_M : ℤ))
        refine ⟨⟨Φfun, hΦ_mem⟩, fun t ht ↦ ?_⟩
        intro γ
        rw [PrincipalSubshift.coe_smul, ShiftSpace.smul_apply, mul_one]
        dsimp only [Φfun]
        have hkr_γ : kroneckerInt d M (-γ) = -(t : ℤ) := by
          have hdig := (baseM_digits_kronecker (by omega) t ht).2
          rw [kroneckerInt_eq]
          have hneg : ∑ i : Fin d, (-γ) i * (M : ℤ) ^ i.val =
              -(∑ i : Fin d, ((γ i).toNat : ℤ) * (M : ℤ) ^ i.val) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Pi.neg_apply, γ, Int.toNat_natCast, neg_mul]
          rw [hneg]
          have hcast : (∑ i : Fin d, ((γ i).toNat : ℤ) * (M : ℤ) ^ i.val) =
              ((kroneckerNat d M γ : ℕ) : ℤ) := by
            rw [kroneckerNat_eq, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by push_cast; rfl
          rw [hcast, hdig]
        have hinv_toAdd : Multiplicative.toAdd (Multiplicative.ofAdd γ)⁻¹ = -γ := by
          rw [← ofAdd_neg, toAdd_ofAdd]
        rw [hinv_toAdd, hkr_γ]
        have harg : -(t : ℤ) + (L - 1 : ℤ) = ((L - 1 - t : ℕ) : ℤ) := by omega
        rw [harg]
        exact hx_eq ⟨L - 1 - t, by omega⟩
      -- Convert (U₀, M)-cover F₀ into a 2ε-cover F ⊆ Y_L with F.card ≤ F₀.card
      let hit0 : Finset (PrincipalSubshift d g) :=
        F₀.filter fun u ↦ ∃ y ∈ Y_L,
          ∀ t : ℕ, (ht : t < L) →
            let γ : Fin d → ℤ := fun i ↦ (((t / M ^ i.val) % M : ℕ) : ℤ)
            dist (y ⟨L - 1 - t, by omega⟩) ((Multiplicative.ofAdd γ • u).1 1) < ε
      let pick1D : (u : PrincipalSubshift d g) → u ∈ hit0 → (Fin L → UnitAddCircle) :=
        fun u hu ↦ Classical.choose (Finset.mem_filter.mp hu).2
      let F : Finset (Fin L → UnitAddCircle) := hit0.attach.image fun u ↦ pick1D u.1 u.2
      have hF_card : F.card ≤ F₀.card :=
        Finset.card_image_le.trans (by rw [Finset.card_attach]; exact Finset.card_filter_le _ _)
      have hF_mem : ∀ y ∈ F, ∀ j : ℕ, (hj : j + r_M < L) →
          ∑ k : Fin (r_M + 1), hTilde.coeff k.val • y ⟨j + k.val, by omega⟩ = 0 := by
        intro y hy
        obtain ⟨⟨u, hu⟩, _, rfl⟩ := Finset.mem_image.mp hy
        exact (Classical.choose_spec (Finset.mem_filter.mp hu).2).1
      have hF_cov : ∀ z : Fin L → UnitAddCircle,
          (∀ j : ℕ, (hj : j + r_M < L) →
            ∑ k : Fin (r_M + 1), hTilde.coeff k.val • z ⟨j + k.val, by omega⟩ = 0) →
          ∃ y ∈ F, ∀ j : Fin L, dist (z j) (y j) < 2 * ε := by
        intro z hz
        obtain ⟨Φz, hΦz⟩ := hex_embed z hz
        obtain ⟨u, huF₀, hzu⟩ := hF₀ Φz (Set.mem_univ _)
        have hdist_u : ∀ t : ℕ, (ht : t < L) →
            let γ : Fin d → ℤ := fun i ↦ (((t / M ^ i.val) % M : ℕ) : ℤ)
            dist (z ⟨L - 1 - t, by omega⟩) ((Multiplicative.ofAdd γ • u).1 1) < ε := by
          intro t ht γ
          rw [← hΦz t ht]
          exact hzu γ (baseM_digits_kronecker (by omega) t ht).1
        have hu_hit : u ∈ hit0 := Finset.mem_filter.mpr ⟨huF₀, ⟨z, hz, hdist_u⟩⟩
        refine ⟨pick1D u hu_hit,
          Finset.mem_image.mpr ⟨⟨u, hu_hit⟩, Finset.mem_attach _ _, rfl⟩, fun j ↦ ?_⟩
        let t := L - 1 - j.val
        have ht : t < L := by omega
        have hj_eq : (⟨L - 1 - t, by omega⟩ : Fin L) = j := Fin.ext (by dsimp; omega)
        have h1 := hdist_u t ht
        have h2 := (Classical.choose_spec (Finset.mem_filter.mp hu_hit).2).2 t ht
        rw [hj_eq] at h1 h2
        linarith [dist_triangle (z j)
          ((Multiplicative.ofAdd (fun i : Fin d ↦ (((t / M ^ i.val) % M : ℕ) : ℤ)) • u).1 1)
          (pick1D u hu_hit j),
          dist_comm
          ((Multiplicative.ofAdd (fun i : Fin d ↦ (((t / M ^ i.val) % M : ℕ) : ℤ)) • u).1 1)
          (pick1D u hu_hit j)]
      -- Apply card_cover_1d_ge with δ = 2 * ε
      have h2ε_small : 4 * (2 * ε) *
          (∑ k : Fin (r_M + 1), |(hTilde.coeff k.val : ℝ)|) < 1 := by
        rw [hTilde_L1]
        have hden : 0 < L1 + 1 := by linarith
        have heq : 4 * (2 * ε) * L1 = L1 / (L1 + 1) := by
          simp only [ε]; field_simp [hden.ne']; ring
        rw [heq, div_lt_one hden]; linarith
      have h1d := card_cover_1d_ge hTilde_deg_pos
        (le_of_lt (lt_of_le_of_lt hTilde_deg_le hR_lt_L)) (by positivity : 0 < 2 * ε)
        h2ε_small F hF_mem hF_cov
      rw [hTilde_M_eq] at h1d
      -- Replace r_M ≤ R_bd in the lower bound
      have hM_ge1 : (1 : ℝ) ≤ (h_M.map (Int.castRingHom ℂ)).mahlerMeasure := by
        have hlc_ne_hM : h_M.leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr (Polynomial.support_nonempty.mp hsupp_hM_ne)
        rw [mahlerMeasure_int_eq_leadingCoeff_mul_prod_unstable
          (Polynomial.support_nonempty.mp hsupp_hM_ne)]
        have hlc1 : (1 : ℝ) ≤ (h_M.leadingCoeff.natAbs : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hlc_ne_hM)
        have hprod1 : (1 : ℝ) ≤
            ((((h_M.map (Int.castRingHom ℝ) * Polynomial.C ((h_M.leadingCoeff : ℝ)⁻¹)).map
              (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ 1 < ‖z‖).map norm).prod := by
          refine one_le_multiset_prod_real _ fun x hx ↦ ?_
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
          exact (Multiset.mem_filter.mp hz).2.le
        nlinarith
      have hnum_le : ((h_M.map (Int.castRingHom ℂ)).mahlerMeasure) ^ (L - R_bd) ≤
          ((h_M.map (Int.castRingHom ℂ)).mahlerMeasure) ^ (L - r_M) :=
        pow_le_pow_right₀ hM_ge1 (by omega)
      have hden_le : (2 * Real.sqrt r_M * (2 * ε)) ^ r_M ≤
          (max 1 (4 * Real.sqrt (R_bd : ℝ) * ε)) ^ R_bd := by
        have hbase_le : 2 * Real.sqrt r_M * (2 * ε) ≤ max 1 (4 * Real.sqrt (R_bd : ℝ) * ε) := by
          have hrt : Real.sqrt (r_M : ℝ) ≤ Real.sqrt (R_bd : ℝ) :=
            Real.sqrt_le_sqrt (Nat.cast_le.mpr hTilde_deg_le)
          have h1 : 2 * Real.sqrt r_M * (2 * ε) ≤ 4 * Real.sqrt (R_bd : ℝ) * ε := by nlinarith
          exact h1.trans (le_max_right _ _)
        have hbase_pos : 0 < 2 * Real.sqrt r_M * (2 * ε) := by
          have : (0 : ℝ) < r_M := Nat.cast_pos.mpr (by omega)
          positivity
        exact (pow_le_pow_left₀ hbase_pos.le hbase_le r_M).trans
          (pow_le_pow_right₀ (le_max_left _ _) hTilde_deg_le)
      calc ((h_M.map (Int.castRingHom ℂ)).mahlerMeasure) ^ (L - R_bd) /
              (max 1 (4 * Real.sqrt (R_bd : ℝ) * ε)) ^ R_bd
          ≤ ((h_M.map (Int.castRingHom ℂ)).mahlerMeasure) ^ (L - r_M) /
              (2 * Real.sqrt r_M * (2 * ε)) ^ r_M := by
            exact div_le_div₀ (by positivity) hnum_le (by
              have : (0 : ℝ) < r_M := Nat.cast_pos.mpr (by omega); positivity) hden_le
        _ ≤ (F.card : ℝ) := h1d
        _ ≤ (F₀.card : ℝ) := Nat.cast_le.mpr hF_card
    -- Since zdCoverMincard ≠ ⊤, it is realized by some finite cover F₀
    obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ℕ, zdCoverMincard d (PrincipalSubshift d g) U₀ M = n₀ :=
      ENat.ne_top_iff_exists.mp htop |>.imp fun _ h ↦ h.symm
    have hex_F₀ : ∃ F₀ : Finset (PrincipalSubshift d g),
        IsZdDynCoverOf d U₀ M Set.univ F₀ ∧ F₀.card = n₀ := by
      by_contra hno; push Not at hno
      have hge : (n₀ + 1 : ℕ∞) ≤ zdCoverMincard d (PrincipalSubshift d g) U₀ M := by
        refine le_zdCoverMincard fun F₀ hF₀ ↦ ?_
        have hle : (n₀ : ℕ∞) ≤ F₀.card := hn₀ ▸ zdCoverMincard_le hF₀
        have hne : F₀.card ≠ n₀ := hno F₀ hF₀
        have hleN : n₀ ≤ F₀.card := Nat.cast_le.mp hle
        exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne hleN hne.symm)
      rw [hn₀] at hge
      have : n₀ + 1 ≤ n₀ := by exact_mod_cast hge
      omega
    obtain ⟨F₀, hF₀_cov, hF₀_card⟩ := hex_F₀
    rw [hn₀, ENat.toENNReal_coe, ENNReal.toReal_natCast, ← hF₀_card]
    exact hcov_bound F₀ hF₀_cov
  -- Step 4: Take (1 / M^d) * log and pass to limsup via Lawton's theorem
  let seq : ℕ → ℝ := fun M ↦
    ((M ^ d : ℕ) : ℝ)⁻¹ *
      (((M ^ d - d * D * M ^ (d - 1) : ℕ) : ℝ) *
          Real.log (((kroneckerPoly d g M).map (Int.castRingHom ℂ)).mahlerMeasure) -
        ((d * D * M ^ (d - 1) : ℕ) : ℝ) *
          Real.log (max 1 (4 * Real.sqrt (d * D * M ^ (d - 1) : ℕ) * ε)))
  have hseq_tendsto : Tendsto seq atTop
      (𝓝 (Real.log (LaurentPolynomialZ.mahlerMeasure g))) := by
    have hcoeff1 : Tendsto (fun M : ℕ ↦
        ((M ^ d : ℕ) : ℝ)⁻¹ * ((M ^ d - d * D * M ^ (d - 1) : ℕ) : ℝ)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun M : ℕ ↦ (1 : ℝ) - (d * D : ℝ) / (M : ℝ)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      rw [sub_zero] at h1
      refine h1.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
      have hM_pos : 0 < M := by omega
      have hM_dD : d * D < M := by omega
      have hpow : M ^ d = M * M ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hle : d * D * M ^ (d - 1) ≤ M ^ d := by
        rw [hpow]; exact Nat.mul_le_mul_right _ hM_dD.le
      rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow]
      have hMp : (M : ℝ) ^ d = (M : ℝ) * (M : ℝ) ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
      have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have hMpow_ne : (M : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hMR
      rw [hMp]; field_simp [hMR, hMpow_ne]
    have hlawton := tendsto_log_mahlerMeasure_kronecker hg_ne hsupp
    have hterm1 : Tendsto (fun M : ℕ ↦
        ((M ^ d : ℕ) : ℝ)⁻¹ * ((M ^ d - d * D * M ^ (d - 1) : ℕ) : ℝ) *
          Real.log (((kroneckerPoly d g M).map (Int.castRingHom ℂ)).mahlerMeasure))
        atTop (𝓝 (Real.log (LaurentPolynomialZ.mahlerMeasure g))) := by
      simpa [one_mul] using hcoeff1.mul hlawton
    have hterm2 : Tendsto (fun M : ℕ ↦
        ((M ^ d : ℕ) : ℝ)⁻¹ * ((d * D * M ^ (d - 1) : ℕ) : ℝ) *
          Real.log (max 1 (4 * Real.sqrt (d * D * M ^ (d - 1) : ℕ) * ε)))
        atTop (𝓝 0) := by
      let C : ℝ := 1 + 4 * ((d * D : ℝ) + 1) * ε
      have hC_pos : 0 < C := by positivity
      have hupper : Tendsto (fun M : ℕ ↦
          (d * D : ℝ) / (M : ℝ) * (Real.log C + (d : ℝ) * Real.log (M : ℝ))) atTop (𝓝 0) := by
        have hlog_div : Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ ↦ Real.log t / t ^ (1 : ℝ)) atTop (𝓝 0) :=
            (isLittleO_log_rpow_atTop zero_lt_one).tendsto_div_nhds_zero
          have h2 := h1.comp tendsto_natCast_atTop_atTop
          simpa only [Function.comp_def, Real.rpow_one] using h2
        have hA : Tendsto (fun M : ℕ ↦ (d * D : ℝ) * Real.log C / (M : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hB : Tendsto (fun M : ℕ ↦ ((d * D : ℝ) * d) * (Real.log (M : ℝ) / (M : ℝ)))
            atTop (𝓝 0) := by
          simpa [mul_zero] using tendsto_const_nhds.mul hlog_div
        have hsum := hA.add hB
        rw [add_zero] at hsum
        refine hsum.congr' (Eventually.of_forall fun M ↦ ?_)
        ring
      refine squeeze_zero' ?_ ?_ hupper
      · refine Eventually.of_forall fun M ↦ ?_
        have hlog_nn : 0 ≤ Real.log (max 1 (4 * Real.sqrt (d * D * M ^ (d - 1) : ℕ) * ε)) :=
          Real.log_nonneg (le_max_left _ _)
        positivity
      · filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
        have hM_pos : 0 < M := by omega
        have hMR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
        have hratio : ((M ^ d : ℕ) : ℝ)⁻¹ * ((d * D * M ^ (d - 1) : ℕ) : ℝ) =
            (d * D : ℝ) / (M : ℝ) := by
          have hMp : (M : ℝ) ^ d = (M : ℝ) * (M : ℝ) ^ (d - 1) := by
            conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
          rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hMp]
          have hMpow_ne : (M : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ hMR
          field_simp [hMR, hMpow_ne]
        rw [hratio]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hsqrt_le : Real.sqrt (d * D * M ^ (d - 1) : ℕ) ≤
            ((d * D : ℝ) + 1) * (M : ℝ) ^ d := by
          have hsq : Real.sqrt (d * D * M ^ (d - 1) : ℕ) ≤
              (((d * D * M ^ (d - 1) : ℕ) : ℝ) + 1) := by
            rw [Real.sqrt_le_iff]
            refine ⟨by positivity, ?_⟩
            nlinarith [Nat.cast_nonneg (α := ℝ) (d * D * M ^ (d - 1))]
          have h1' : (((d * D * M ^ (d - 1) : ℕ) : ℝ) + 1) ≤
              ((d * D : ℝ) + 1) * (M : ℝ) ^ d := by
            have hpow_le : (M : ℝ) ^ (d - 1) ≤ (M : ℝ) ^ d :=
              pow_le_pow_right₀ hM1 (Nat.sub_le d 1)
            have hMd1 : (1 : ℝ) ≤ (M : ℝ) ^ d := one_le_pow₀ hM1
            push_cast
            nlinarith [mul_le_mul_of_nonneg_left hpow_le (show (0 : ℝ) ≤ d * D by positivity)]
          exact hsq.trans h1'
        have hmax_le : max 1 (4 * Real.sqrt (d * D * M ^ (d - 1) : ℕ) * ε) ≤ C * (M : ℝ) ^ d := by
          have hMd1 : (1 : ℝ) ≤ (M : ℝ) ^ d := one_le_pow₀ hM1
          have hC1 : (1 : ℝ) ≤ C := by
            simp only [C]
            linarith [show (0 : ℝ) ≤ 4 * ((d * D : ℝ) + 1) * ε by positivity]
          refine max_le ?_ ?_
          · nlinarith
          · simp only [C]
            nlinarith
        have hlog_le : Real.log (max 1 (4 * Real.sqrt (d * D * M ^ (d - 1) : ℕ) * ε)) ≤
            Real.log (C * (M : ℝ) ^ d) :=
          Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) hmax_le
        rwa [Real.log_mul hC_pos.ne' (pow_ne_zero d hMR), Real.log_pow] at hlog_le
    have hdiff := hterm1.sub hterm2
    rw [sub_zero] at hdiff
    refine hdiff.congr' (Eventually.of_forall fun M ↦ ?_)
    simp only [seq]; ring
  have hev_le : ∀ᶠ M : ℕ in atTop,
      (seq M : EReal) ≤
        (ENNReal.log (zdCoverMincard d (PrincipalSubshift d g) U₀ M) : EReal) /
          ((M ^ d : ℕ) : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop M₀] with M hM
    have hM_pos : 0 < M := by omega
    have hMd_pos : 0 < M ^ d := pow_pos hM_pos d
    have hkr_ne : kroneckerPoly d g M ≠ 0 :=
      kroneckerPoly_ne_zero_of_large hg_ne hsupp hD (by omega)
    rcases hM_bound M hM with hbd | htop
    · have hM_ge1 : (1 : ℝ) ≤ ((kroneckerPoly d g M).map (Int.castRingHom ℂ)).mahlerMeasure := by
        rw [mahlerMeasure_int_eq_leadingCoeff_mul_prod_unstable hkr_ne]
        have hlc1 : (1 : ℝ) ≤ ((kroneckerPoly d g M).leadingCoeff.natAbs : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr
            (Polynomial.leadingCoeff_ne_zero.mpr hkr_ne))
        have hprod1 : (1 : ℝ) ≤
            (((((kroneckerPoly d g M).map (Int.castRingHom ℝ) *
                Polynomial.C (((kroneckerPoly d g M).leadingCoeff : ℝ)⁻¹)).map
              (algebraMap ℝ ℂ)).roots.filter fun z : ℂ ↦ 1 < ‖z‖).map norm).prod := by
          refine one_le_multiset_prod_real _ fun x hx ↦ ?_
          obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
          exact (Multiset.mem_filter.mp hz).2.le
        nlinarith
      have hden_pos : 0 < (max 1 (4 * Real.sqrt (d * D * M ^ (d - 1) : ℕ) * ε)) ^
          (d * D * M ^ (d - 1)) := by
        have h1 : (0 : ℝ) < max 1 (4 * Real.sqrt (d * D * M ^ (d - 1) : ℕ) * ε) :=
          lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        positivity
      have hlhs_pos : 0 < (((kroneckerPoly d g M).map (Int.castRingHom ℂ)).mahlerMeasure) ^
          (M ^ d - d * D * M ^ (d - 1)) /
          (max 1 (4 * Real.sqrt (d * D * M ^ (d - 1) : ℕ) * ε)) ^ (d * D * M ^ (d - 1)) :=
        div_pos (pow_pos (lt_of_lt_of_le zero_lt_one hM_ge1) _) hden_pos
      have hval_pos : 0 < (zdCoverMincard d (PrincipalSubshift d g) U₀ M : ℝ≥0∞).toReal :=
        lt_of_lt_of_le hlhs_pos hbd
      have hmin_ne0 : (zdCoverMincard d (PrincipalSubshift d g) U₀ M : ℝ≥0∞) ≠ 0 := by
        intro h0; rw [h0, ENNReal.toReal_zero] at hval_pos; exact lt_irrefl 0 hval_pos
      have hmin_ne_top : (zdCoverMincard d (PrincipalSubshift d g) U₀ M : ℝ≥0∞) ≠ ⊤ := by
        intro htop'; rw [htop', ENNReal.toReal_top] at hval_pos; exact lt_irrefl 0 hval_pos
      have hlog_eq : ENNReal.log (zdCoverMincard d (PrincipalSubshift d g) U₀ M : ℝ≥0∞) =
          (Real.log (zdCoverMincard d (PrincipalSubshift d g) U₀ M : ℝ≥0∞).toReal : EReal) :=
        ENNReal.log_pos_real hmin_ne0 hmin_ne_top
      rw [hlog_eq, ← EReal.coe_natCast, ← EReal.coe_div, EReal.coe_le_coe_iff]
      have hlog_bd := Real.log_le_log hlhs_pos hbd
      rw [Real.log_div (pow_pos (lt_of_lt_of_le zero_lt_one hM_ge1) _).ne' hden_pos.ne',
        Real.log_pow, Real.log_pow] at hlog_bd
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hlog_bd (inv_nonneg.mpr (Nat.cast_nonneg _))
    · rw [htop, ENat.toENNReal_top, ENNReal.log_top]
      have hpos_er : (0 : EReal) < ((M ^ d : ℕ) : EReal) := by exact_mod_cast hMd_pos
      have htop_div : (⊤ : EReal) / ((M ^ d : ℕ) : EReal) = ⊤ :=
        EReal.top_div_of_pos_ne_top hpos_er (EReal.natCast_ne_top _)
      rw [htop_div]
      exact le_top
  have hlimsup_eq : Filter.limsup (fun M : ℕ ↦ (seq M : EReal)) atTop =
      (Real.log (LaurentPolynomialZ.mahlerMeasure g) : EReal) :=
    (continuous_coe_real_ereal.tendsto _ |>.comp hseq_tendsto).limsup_eq
  rw [← hlimsup_eq]
  exact Filter.limsup_le_limsup hev_le (by isBoundedDefault) (by isBoundedDefault)

end EntropyLowerBound

end PaperLib.Dynamics.TopologicalEntropy
