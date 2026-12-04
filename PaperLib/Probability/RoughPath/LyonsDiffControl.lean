module

public import PaperLib.Probability.RoughPath.LyonsExtension

/-!
# Difference Controls and Local Uniform Bounds for Rough-Path Stability

In Lean with standard axioms, the levelwise rough-path difference control `roughDiffControl`,
its control properties on $[a, b]$, domination by the inhomogeneous $p$-variation metric, and the
uniform ball bound `roughSignature_ball_bound` on `roughSignatureLevelLeAux` over unit metric
balls around a geometric $p$-rough path.

## Main declarations

- `ProbabilityTheory.roughDiffControl`, `ProbabilityTheory.isControlOn_roughDiffControl`,
  `ProbabilityTheory.norm_sub_pRoughPath_le_roughDiffControl`,
  `ProbabilityTheory.roughDiffControl_le_of_dist`: levelwise difference $p$-variation control on
  $[a, b]$ and its metric bound.
- `ProbabilityTheory.roughControl_le_ball`, `ProbabilityTheory.roughSignature_ball_bound`: uniform
  control and signature bounds on unit balls around a geometric $p$-rough path $\mathbf{X}_0$.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section DifferenceControlAndBounds

/-- Difference control on $[a, b]$ of two $p$-rough paths $X, Y$: sum of levelwise difference
$p$-variations $\|X^{(k)} - Y^{(k)}\|_{(p/k)\text{-var}; [s, t]}^{p/k}$ when $s \le t$. -/
noncomputable def roughDiffControl {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X Y : PRoughPath d hp a b) (st : ℝ × ℝ) : ℝ≥0 :=
  if st.1 ≤ st.2 then
    ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
      Real.toNNReal (pVarOn (p / (k.1 : ℝ))
        (fun u v ↦ pRoughPathExt X k.1 u v - pRoughPathExt Y k.1 u v) st.1 st.2 ^ (p / (k.1 : ℝ)))
  else 0

@[simp, grind =]
theorem roughDiffControl_of_gt {d : ℕ} {p a b : ℝ} {hp : 1 ≤ p}
    (X Y : PRoughPath d hp a b) {s t : ℝ} (hts : t < s) :
    roughDiffControl X Y (s, t) = 0 := by
  simp [roughDiffControl, not_le.mpr hts]

theorem isControlOn_roughDiffControl {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X Y : PRoughPath d hp a b) :
    RoughPath.IsControlOn (roughDiffControl X Y) (Set.Icc a b) := by
  refine ⟨fun t ht ↦ ?_, fun s u t hs hu ht hsu hut ↦ ?_⟩
  · simp only [roughDiffControl, le_rfl, ↓reduceIte]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk1)
    have hdiag : pRoughPathExt X k.1 t t - pRoughPathExt Y k.1 t t = 0 := by
      rw [pRoughPathExt_mem X k.2 ht ht, pRoughPathExt_mem Y k.2 ht ht,
        X.hasFinitePVar.1.diag_eq_tensorOne ⟨t, ht⟩, Y.hasFinitePVar.1.diag_eq_tensorOne ⟨t, ht⟩,
        sub_self]
    rw [pVarOn_self hq hdiag, Real.zero_rpow hq.ne', Real.toNNReal_zero]
  · rw [← NNReal.coe_le_coe, NNReal.coe_add]
    simp only [roughDiffControl, hsu, hut, hsu.trans hut, ↓reduceIte, NNReal.coe_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
    have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk1)
    have hq1 : 1 ≤ p / (k.1 : ℝ) := one_le_div_of_le_floor hp hk1
    have hfinX : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) s t ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ePVarOn_mono_Icc hq _ hs.1 ht.2)
      rw [ePVarOn_eq_ePVar]
      have heq : (fun u v : Set.Icc a b ↦ pRoughPathExt X k.1 u.1 v.1) =
          fun u v ↦ X.toFun u v k := by funext u v; exact pRoughPathExt_mem X k.2 u.2 v.2
      rw [heq]; exact (X.hasFinitePVar.2 k hk1).ne
    have hfinY : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt Y k.1) s t ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ePVarOn_mono_Icc hq _ hs.1 ht.2)
      rw [ePVarOn_eq_ePVar]
      have heq : (fun u v : Set.Icc a b ↦ pRoughPathExt Y k.1 u.1 v.1) =
          fun u v ↦ Y.toFun u v k := by funext u v; exact pRoughPathExt_mem Y k.2 u.2 v.2
      rw [heq]; exact (Y.hasFinitePVar.2 k hk1).ne
    have hfin : ePVarOn (p / (k.1 : ℝ))
        (fun u v ↦ pRoughPathExt X k.1 u v - pRoughPathExt Y k.1 u v) s t ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_
        (ePVarOn_add_le hq1 (pRoughPathExt X k.1) (fun u v ↦ -pRoughPathExt Y k.1 u v) s t)
      rw [ePVarOn_neg]; exact ENNReal.add_ne_top.mpr ⟨hfinX, hfinY⟩
    have hadd := pVarOn_rpow_add_le hq hfin hsu hut
    rw [Real.coe_toNNReal _ (Real.rpow_nonneg (pVarOn_nonneg ..) _),
      Real.coe_toNNReal _ (Real.rpow_nonneg (pVarOn_nonneg ..) _),
      Real.coe_toNNReal _ (Real.rpow_nonneg (pVarOn_nonneg ..) _)]
    exact hadd

theorem norm_sub_pRoughPath_le_roughDiffControl {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X Y : PRoughPath d hp a b) {k : Fin (⌊p⌋₊ + 1)} (hk : 1 ≤ k.1)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    ‖X.toFun ⟨s, has, hst.trans htb⟩ ⟨t, has.trans hst, htb⟩ k -
        Y.toFun ⟨s, has, hst.trans htb⟩ ⟨t, has.trans hst, htb⟩ k‖ ≤
      (roughDiffControl X Y (s, t) : ℝ) ^ ((k.1 : ℝ) / p) := by
  have hk_pos : (0 : ℝ) < (k.1 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp_pos : (0 : ℝ) < p := zero_lt_one.trans_le hp
  have hq : 0 < p / (k.1 : ℝ) := div_pos hp_pos hk_pos
  have hq1 : 1 ≤ p / (k.1 : ℝ) := one_le_div_of_le_floor hp hk
  have hfinX : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) s t ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ePVarOn_mono_Icc hq _ has htb)
    rw [ePVarOn_eq_ePVar]
    have heq : (fun u v : Set.Icc a b ↦ pRoughPathExt X k.1 u.1 v.1) =
        fun u v ↦ X.toFun u v k := by funext u v; exact pRoughPathExt_mem X k.2 u.2 v.2
    rw [heq]; exact (X.hasFinitePVar.2 k hk).ne
  have hfinY : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt Y k.1) s t ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ePVarOn_mono_Icc hq _ has htb)
    rw [ePVarOn_eq_ePVar]
    have heq : (fun u v : Set.Icc a b ↦ pRoughPathExt Y k.1 u.1 v.1) =
        fun u v ↦ Y.toFun u v k := by funext u v; exact pRoughPathExt_mem Y k.2 u.2 v.2
    rw [heq]; exact (Y.hasFinitePVar.2 k hk).ne
  have hfin : ePVarOn (p / (k.1 : ℝ))
      (fun u v ↦ pRoughPathExt X k.1 u v - pRoughPathExt Y k.1 u v) s t ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (ePVarOn_add_le hq1 (pRoughPathExt X k.1) (fun u v ↦ -pRoughPathExt Y k.1 u v) s t)
    rw [ePVarOn_neg]; exact ENNReal.add_ne_top.mpr ⟨hfinX, hfinY⟩
  have h1 : ‖X.toFun ⟨s, has, hst.trans htb⟩ ⟨t, has.trans hst, htb⟩ k -
      Y.toFun ⟨s, has, hst.trans htb⟩ ⟨t, has.trans hst, htb⟩ k‖ ≤
      pVarOn (p / (k.1 : ℝ)) (fun u v ↦ pRoughPathExt X k.1 u v - pRoughPathExt Y k.1 u v) s t := by
    have hle := norm_le_pVarOn hq hfin le_rfl hst le_rfl
    rwa [pRoughPathExt_mem X k.2 ⟨has, hst.trans htb⟩ ⟨has.trans hst, htb⟩,
      pRoughPathExt_mem Y k.2 ⟨has, hst.trans htb⟩ ⟨has.trans hst, htb⟩] at hle
  have h2 : pVarOn (p / (k.1 : ℝ))
        (fun u v ↦ pRoughPathExt X k.1 u v - pRoughPathExt Y k.1 u v) s t ^ (p / (k.1 : ℝ)) ≤
      (roughDiffControl X Y (s, t) : ℝ) := by
    simp only [roughDiffControl, hst, ↓reduceIte, NNReal.coe_sum]
    have hsng := Finset.single_le_sum (f := fun j : Fin (⌊p⌋₊ + 1) ↦
        (Real.toNNReal (pVarOn (p / (j.1 : ℝ))
          (fun u v ↦ pRoughPathExt X j.1 u v - pRoughPathExt Y j.1 u v) s t ^
          (p / (j.1 : ℝ))) : ℝ))
      (fun _ _ ↦ NNReal.coe_nonneg _)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩ :
        k ∈ Finset.univ.filter (fun j : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ j.1))
    rwa [Real.coe_toNNReal _ (Real.rpow_nonneg (pVarOn_nonneg ..) _)] at hsng
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (pVarOn_nonneg ..) _) h2
    (div_nonneg hk_pos.le hp_pos.le)
  rw [← Real.rpow_mul (pVarOn_nonneg ..)] at hrpow
  have hexp : p / (k.1 : ℝ) * ((k.1 : ℝ) / p) = 1 := by field_simp [hp_pos.ne', hk_pos.ne']
  rw [hexp, Real.rpow_one] at hrpow
  exact h1.trans hrpow

theorem roughDiffControl_le_of_dist {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X Y : PRoughPath d hp a b) (hab : a ≤ b) :
    (roughDiffControl X Y (a, b) : ℝ) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        (dist X Y) ^ (p / (k.1 : ℝ)) := by
  simp only [roughDiffControl, hab, ↓reduceIte, NNReal.coe_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk1)
  rw [Real.coe_toNNReal _ (Real.rpow_nonneg (pVarOn_nonneg ..) _)]
  exact Real.rpow_le_rpow (pVarOn_nonneg ..)
    (pVarOn_sub_le_dist_pRoughPath hp X Y hk1 le_rfl le_rfl) hq.le

theorem roughControl_le_ball {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X₀ X : PRoughPath d hp a b) (hdist : dist X X₀ ≤ 1) {s t : ℝ}
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    (roughControl X (s, t) : ℝ) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin (⌊p⌋₊ + 1) ↦ 1 ≤ k.1),
        (pVarOn (p / (k.1 : ℝ)) (pRoughPathExt X₀ k.1) a b + 1) ^ (p / (k.1 : ℝ)) := by
  rw [roughControl_of_le X hst]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k.1 := (Finset.mem_filter.mp hk).2
  have hq : 0 < p / (k.1 : ℝ) := zero_lt_one.trans_le (one_le_div_of_le_floor hp hk1)
  have hq1 : 1 ≤ p / (k.1 : ℝ) := one_le_div_of_le_floor hp hk1
  have hfinX₀ : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X₀ k.1) a b ≠ ⊤ := by
    rw [ePVarOn_eq_ePVar]
    have heq : (fun u v : Set.Icc a b ↦ pRoughPathExt X₀ k.1 u.1 v.1) =
        fun u v ↦ X₀.toFun u v k := by funext u v; exact pRoughPathExt_mem X₀ k.2 u.2 v.2
    rw [heq]; exact (X₀.hasFinitePVar.2 k hk1).ne
  have hfinX₀_st : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X₀ k.1) s t ≠ ⊤ :=
    ne_top_of_le_ne_top hfinX₀ (ePVarOn_mono_Icc hq _ has htb)
  have hfinX_st : ePVarOn (p / (k.1 : ℝ)) (pRoughPathExt X k.1) s t ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (ePVarOn_mono_Icc hq _ has htb)
    rw [ePVarOn_eq_ePVar]
    have heq : (fun u v : Set.Icc a b ↦ pRoughPathExt X k.1 u.1 v.1) =
        fun u v ↦ X.toFun u v k := by funext u v; exact pRoughPathExt_mem X k.2 u.2 v.2
    rw [heq]; exact (X.hasFinitePVar.2 k hk1).ne
  have hfin_diff : ePVarOn (p / (k.1 : ℝ))
      (fun u v ↦ pRoughPathExt X k.1 u v - pRoughPathExt X₀ k.1 u v) s t ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_
      (ePVarOn_add_le hq1 (pRoughPathExt X k.1) (fun u v ↦ -pRoughPathExt X₀ k.1 u v) s t)
    rw [ePVarOn_neg]; exact ENNReal.add_ne_top.mpr ⟨hfinX_st, hfinX₀_st⟩
  have htri := pVarOn_add_le hq1 hfinX₀_st hfin_diff
  have hsum_eq : (fun u v ↦ pRoughPathExt X₀ k.1 u v +
      (pRoughPathExt X k.1 u v - pRoughPathExt X₀ k.1 u v)) = pRoughPathExt X k.1 := by
    funext u v; ring
  rw [hsum_eq] at htri
  have hmono := pVarOn_mono_Icc hq hfinX₀ has htb
  have hsub := pVarOn_sub_le_dist_pRoughPath hp X X₀ hk1 has htb
  refine Real.rpow_le_rpow (pVarOn_nonneg ..) ?_ hq.le
  linarith

/-- Uniform control bound on the unit ball around $X_0$ for all levels $M$. -/
theorem roughSignature_ball_bound {d : ℕ} {p a b : ℝ} (hp : 1 ≤ p)
    (X₀ : GeometricPRoughPath d hp a b) :
    ∀ M : ℕ, ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ (X : GeometricPRoughPath d hp a b), dist X X₀ ≤ 1 →
        ∀ k, 1 ≤ k → k ≤ M → ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
          ‖roughSignatureLevelLeAux X.1 M s t k‖ ≤
            C k * (roughControl X.1 (s, t) : ℝ) ^ ((k : ℝ) / p) := by
  intro M
  induction M with
  | zero =>
    refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ k hk1 hk0 ↦ absurd (hk1.trans hk0) (by omega)⟩
  | succ M0 ih =>
    obtain ⟨C0, hC0_nn, hC0_bd⟩ := ih
    by_cases hM1 : M0 + 1 ≤ ⌊p⌋₊
    · refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun X _ k hk1 hkM {s t} has hst htb ↦ ?_⟩
      rw [one_mul]
      have hs : s ∈ Set.Icc a b := ⟨has, hst.trans htb⟩
      have ht : t ∈ Set.Icc a b := ⟨has.trans hst, htb⟩
      have heq : roughSignatureLevelLeAux X.1 (M0 + 1) s t k =
          X.1.toFun ⟨s, hs⟩ ⟨t, ht⟩ ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩ := by
        funext w; rw [roughSignatureLevelLeAux_base X.1 hM1]; simp [hkM, hs, ht]
      rw [heq]
      exact norm_pRoughPath_le_roughControl X.1
        (k := ⟨k, Nat.lt_succ_of_le (hkM.trans hM1)⟩) hk1 has hst htb
    · have hM0 : ⌊p⌋₊ ≤ M0 := by omega
      have hθ : 1 < ((M0 + 1 : ℕ) : ℝ) / p := by
        rw [one_lt_div (zero_lt_one.trans_le hp)]; exact Nat.lt_of_floor_lt (by omega)
      set K : ℝ := ∑ j : Fin M0, C0 (j.1 + 1) * C0 (M0 - j.1)
      have hK : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hC0_nn _) (hC0_nn _)
      set Cnext : ℝ := K * RoughPath.sewingConst (((M0 + 1 : ℕ) : ℝ) / p)
      have hCnext : 0 ≤ Cnext := mul_nonneg hK (RoughPath.sewingConst_pos hθ).le
      refine ⟨fun k ↦ if k ≤ M0 then C0 k else Cnext,
        fun k ↦ by by_cases hk : k ≤ M0 <;> simp [hk, hC0_nn k, hCnext],
        fun X hdist k hk1 hkM {s t} has hst htb ↦ ?_⟩
      rcases le_or_gt k M0 with hk0 | hgt0
      · simp only [hk0, ↓reduceIte]
        have heq : roughSignatureLevelLeAux X.1 (M0 + 1) s t k =
            roughSignatureLevelLeAux X.1 M0 s t k := by
          funext w; rw [roughSignatureLevelLeAux_succ X.1 hM0]; simp [hk0]
        rw [heq]; exact hC0_bd X hdist k hk1 hk0 has hst htb
      · have hk1' : k = M0 + 1 := by omega
        subst hk1'
        simp only [show ¬ (M0 + 1 ≤ M0) by omega, ↓reduceIte]
        let prev := roughSignatureLevelLeAux X.1 M0
        let Ξ := lyonsNextGerm prev a M0
        have hω := isControlOn_roughControl X.1
        have hω_cont := continuousOn_roughControl_geometric hp X
        have hcob_eq : ∀ {u v z : ℝ}, u ∈ Set.Icc a b → v ∈ Set.Icc a b → z ∈ Set.Icc a b →
            ∀ w : Fin (M0 + 1) → Fin d,
              RoughPath.germCoboundary Ξ (u, v, z) w =
                -∑ j : Fin M0,
                  prev u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩) *
                    prev v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩) :=
          fun {u v z} hu hv hz w ↦ lyons_germCoboundary_eq prev M0
            (fun {_ _} h1 h2 ↦ roughSignatureLevelLeAux_zero X.1 M0 h1 h2)
            (roughSignatureLevelLeAux_properties hp X M0).1 hu hv hz w
        have hcob_bd : ∀ ⦃u v z : ℝ⦄, u ∈ Set.Icc a b → v ∈ Set.Icc a b → z ∈ Set.Icc a b →
            u ≤ v → v ≤ z →
            ‖RoughPath.germCoboundary Ξ (u, v, z)‖ ≤
              K * (roughControl X.1 (u, z) : ℝ) ^ (((M0 + 1 : ℕ) : ℝ) / p) := by
          intro u v z hu hv hz huv hvz
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun w ↦ ?_
          rw [hcob_eq hu hv hz w, Real.norm_eq_abs, abs_neg]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          dsimp only [K]; rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have h1 : |prev u v (j.1 + 1) (fun i ↦ w ⟨i.1, by omega⟩)| ≤
              C0 (j.1 + 1) * (roughControl X.1 (u, v) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) :=
            (norm_le_pi_norm (prev u v (j.1 + 1)) _).trans
              (hC0_bd X hdist (j.1 + 1) (by omega) (by omega) hu.1 huv hv.2)
          have h2 : |prev v z (M0 - j.1) (fun i ↦ w ⟨j.1 + 1 + i.1, by omega⟩)| ≤
              C0 (M0 - j.1) * (roughControl X.1 (v, z) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p) :=
            (norm_le_pi_norm (prev v z (M0 - j.1)) _).trans
              (hC0_bd X hdist (M0 - j.1) (by omega) (by omega) hv.1 hvz hz.2)
          have hωuv_le : (roughControl X.1 (u, v) : ℝ) ≤ (roughControl X.1 (u, z) : ℝ) := by
            exact_mod_cast hω.mono_endpoints hu hu hv hz le_rfl huv hvz
          have hωvz_le : (roughControl X.1 (v, z) : ℝ) ≤ (roughControl X.1 (u, z) : ℝ) := by
            exact_mod_cast hω.mono_endpoints hu hv hz hz huv hvz le_rfl
          have h1' := h1.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (NNReal.coe_nonneg _) hωuv_le (by positivity)) (hC0_nn _))
          have h2' := h2.trans (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (NNReal.coe_nonneg _) hωvz_le (by positivity)) (hC0_nn _))
          refine (mul_le_mul h1' h2' (abs_nonneg _) (mul_nonneg (hC0_nn _)
            (Real.rpow_nonneg (NNReal.coe_nonneg _) _))).trans_eq ?_
          have hexp : (((j.1 + 1 : ℕ) : ℝ) / p) + (((M0 - j.1 : ℕ) : ℝ) / p) =
              ((M0 + 1 : ℕ) : ℝ) / p := by
            have hj_le : j.1 ≤ M0 := j.isLt.le
            have hnat : j.1 + 1 + (M0 - j.1) = M0 + 1 := by omega
            rw [← add_div, ← Nat.cast_add, hnat]
          calc C0 (j.1 + 1) * (roughControl X.1 (u, z) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) *
                  (C0 (M0 - j.1) * (roughControl X.1 (u, z) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p))
              = (C0 (j.1 + 1) * C0 (M0 - j.1)) *
                  ((roughControl X.1 (u, z) : ℝ) ^ (((j.1 + 1 : ℕ) : ℝ) / p) *
                    (roughControl X.1 (u, z) : ℝ) ^ (((M0 - j.1 : ℕ) : ℝ) / p)) := by ring
            _ = C0 (j.1 + 1) * C0 (M0 - j.1) *
                  (roughControl X.1 (u, z) : ℝ) ^ (((M0 + 1 : ℕ) : ℝ) / p) := by
                congr 1
                rcases eq_or_lt_of_le (NNReal.coe_nonneg (roughControl X.1 (u, z))) with h0 | hpos
                · rw [← h0, Real.zero_rpow (by positivity), zero_mul,
                    Real.zero_rpow (by positivity)]
                · rw [← Real.rpow_add hpos, hexp]
        have hs : s ∈ Set.Icc a b := ⟨has, hst.trans htb⟩
        have ht : t ∈ Set.Icc a b := ⟨has.trans hst, htb⟩
        have heq : roughSignatureLevelLeAux X.1 (M0 + 1) s t (M0 + 1) =
            RoughPath.sewingMap Ξ (s, t) - Ξ (s, t) := by
          funext w; rw [roughSignatureLevelLeAux_succ X.1 hM0]; simp [hst, prev, Ξ]
        rw [heq]
        exact RoughPath.norm_sewingMap_sub_le_of_control hω hω_cont hθ hK hcob_bd hs ht hst

end DifferenceControlAndBounds

end ProbabilityTheory
