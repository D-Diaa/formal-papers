module

public import PaperLib.Dynamics.NilfactorGowers.MultiFreqOrtho

/-!
# Nonnegative Rosenthal and Degree-`k` U-Statistic Moment Inequalities

Finite-product-space moment inequalities for the Ionescu–Wainger multi-frequency square-function
induction:

1. **Nonnegative Rosenthal inequality** (`rosenthal_nonneg_pow_le`): bounds the `r`-th moment of a
   sum of independent nonnegative random variables by `C(r) * ((∑ 𝔼[Y_i])^r + ∑ 𝔼[Y_i^r])`.
2. **Coordinate-subset averages** (`finAvgOn`) and Fubini factorization (`finAvgOn_union`,
   `finAvgOn_comm`).
3. **Nonnegative degree-`k` U-statistic `L^r` moment inequality** (`ustat_nonneg_pow_le`):
   decouples degree-`k` nonnegative U-statistics via random `k`-colorings and Rosenthal peeling.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open Finset MeasureTheory

namespace MeasureTheory.IonescuWainger

/-- Independence factorization on a finite product type: separating one coordinate `i₀ ∈ s`. -/
lemma finAvg_pi_mul_indep {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {G : ι → Type*} [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    {i₀ : ι} (hi₀ : i₀ ∈ s) (u : G i₀ → ℝ) (v : ((i : s) → G i) → ℝ)
    (hv_indep : ∀ g₁ g₂ : (i : s) → G i, (∀ i : s, i.1 ≠ i₀ → g₁ i = g₂ i) → v g₁ = v g₂) :
    finAvg (fun g : (i : s) → G i ↦ u (g ⟨i₀, hi₀⟩) * v g) =
      finAvg u * finAvg v := by
  let s' : Finset ι := s.erase i₀
  let e : ((i : s) → G i) ≃ G i₀ × ((i : s') → G i) :=
    { toFun := fun g ↦ (g ⟨i₀, hi₀⟩, fun j ↦ g ⟨j.1, Finset.mem_of_mem_erase j.2⟩)
      invFun := fun ⟨x, g'⟩ ⟨i, hi⟩ ↦
        if h : i = i₀ then h ▸ x else g' ⟨i, Finset.mem_erase.mpr ⟨h, hi⟩⟩
      left_inv := fun g ↦ by
        funext ⟨i, hi⟩
        by_cases h : i = i₀
        · subst h; simp
        · simp [h]
      right_inv := fun ⟨x, g'⟩ ↦ by
        ext
        · simp
        · rename_i j
          have hne : j.1 ≠ i₀ := (Finset.mem_erase.mp j.2).1
          simp [hne] }
  let v' : ((i : s') → G i) → ℝ := fun g' ↦ v (e.symm (Classical.arbitrary (G i₀), g'))
  have hv_eq : ∀ x g', v (e.symm (x, g')) = v' g' := fun x g' ↦
    hv_indep _ _ fun ⟨i, hi⟩ hne ↦ by simp [e, hne]
  have hcard : Fintype.card ((i : s) → G i) = Fintype.card (G i₀) * Fintype.card ((i : s') → G i) :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  have hsum_lhs : ∑ g : (i : s) → G i, u (g ⟨i₀, hi₀⟩) * v g =
      (∑ x : G i₀, u x) * ∑ g' : (i : s') → G i, v' g' := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hpt : ∀ x : G i₀,
        ∑ g' : (i : s') → G i, u (e.symm (x, g') ⟨i₀, hi₀⟩) * v (e.symm (x, g')) =
        u x * ∑ g' : (i : s') → G i, v' g' := fun x ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g' _ ↦ ?_
      rw [hv_eq x g']
      simp [e]
    simp_rw [hpt, ← Finset.sum_mul]
  have hsum_v : ∑ g : (i : s) → G i, v g =
      (Fintype.card (G i₀) : ℝ) * ∑ g' : (i : s') → G i, v' g' := by
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    simp_rw [hv_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hG0 : (Fintype.card (G i₀) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [finAvg_def, hcard, Nat.cast_mul, mul_inv, hsum_lhs, hsum_v]
  field_simp [hG0]

/-- Explicit constant for the nonnegative Rosenthal inequality at exponent `r`. -/
def rosenthalConst : ℕ → ℝ≥0
  | 0 => 1
  | 1 => 1
  | r + 1 => 2 ^ (r + 1) * (rosenthalConst r + 1)

/-- **Nonnegative Rosenthal inequality** on a finite product space:
For independent nonnegative functions `Y i : G i → ℝ` (`i ∈ s`) and `r ≥ 1`,
`𝔼[(∑ i ∈ s, Y i)^r] ≤ C_ros(r) * ((∑ i ∈ s, 𝔼[Y i])^r + ∑ i ∈ s, 𝔼[Y i ^ r])`. -/
public theorem rosenthal_nonneg_pow_le {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {G : ι → Type*} [∀ i, Fintype (G i)] [∀ i, Nonempty (G i)]
    {Y : (i : ι) → G i → ℝ} (hY : ∀ i ∈ s, ∀ x : G i, 0 ≤ Y i x) :
    ∀ {r : ℕ}, 1 ≤ r →
      finAvg (fun g : (i : s) → G i ↦ (∑ i : s, Y i.1 (g i)) ^ r) ≤
        (rosenthalConst r : ℝ) *
          ((∑ i ∈ s, finAvg (Y i)) ^ r + ∑ i ∈ s, finAvg (fun x : G i ↦ Y i x ^ r)) := by
  intro r
  induction r with
  | zero => intro h; omega
  | succ r ih =>
    intro _
    cases r with
    | zero =>
      simp only [Nat.zero_add, pow_one, rosenthalConst, NNReal.coe_one, one_mul]
      have hlin : finAvg (fun g : (i : s) → G i ↦ ∑ i : s, Y i.1 (g i)) =
          ∑ i ∈ s, finAvg (Y i) := by
        rw [finAvg_sum]
        rw [← Finset.sum_attach s (fun i ↦ finAvg (Y i))]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have h1 := finAvg_pi_mul_indep (s := s) (G := G) i.2 (Y i.1) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
        simpa [finAvg_const] using h1
      rw [hlin]
      have hnn : 0 ≤ ∑ i ∈ s, finAvg (Y i) :=
        Finset.sum_nonneg fun i hi ↦ finAvg_nonneg (hY i hi)
      linarith
    | succ r =>
      set m : ℕ := r + 1 with hm_def
      have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      set M₁ : ℝ := ∑ i ∈ s, finAvg (Y i)
      set Mm : ℝ := ∑ i ∈ s, finAvg (fun x : G i ↦ Y i x ^ m)
      set Mm1 : ℝ := ∑ i ∈ s, finAvg (fun x : G i ↦ Y i x ^ (m + 1))
      have hM₁_nn : 0 ≤ M₁ := Finset.sum_nonneg fun i hi ↦ finAvg_nonneg (hY i hi)
      -- Pointwise peeling: `(∑ Y_i)^(m+1) ≤ 2^m ∑_i (Y_i^(m+1) + Y_i S_i^m)`
      have hpt : ∀ g : (i : s) → G i,
          (∑ i : s, Y i.1 (g i)) ^ (m + 1) ≤
            (2 : ℝ) ^ m * (∑ i : s, Y i.1 (g i) ^ (m + 1)) +
              (2 : ℝ) ^ m * ∑ i : s, Y i.1 (g i) *
                (∑ j ∈ (Finset.univ : Finset s).erase i, Y j.1 (g j)) ^ m := by
        intro g
        have hS : ∀ i : s, ∑ j : s, Y j.1 (g j) =
            Y i.1 (g i) + ∑ j ∈ (Finset.univ : Finset s).erase i, Y j.1 (g j) := fun i ↦
          (Finset.add_sum_erase Finset.univ (fun j : s ↦ Y j.1 (g j)) (Finset.mem_univ i)).symm
        have hpow_le : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
            (a + b) ^ m ≤ (2 : ℝ) ^ m * (a ^ m + b ^ m) := fun a b ha hb ↦ by
          have h2 : a + b ≤ 2 * max a b := by
            have := le_max_left a b; have := le_max_right a b; linarith
          calc (a + b) ^ m ≤ (2 * max a b) ^ m := pow_le_pow_left₀ (add_nonneg ha hb) h2 m
            _ = 2 ^ m * (max a b) ^ m := mul_pow _ _ _
            _ ≤ 2 ^ m * (a ^ m + b ^ m) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rcases le_total a b with hab | hba
                · rw [max_eq_right hab]; linarith [pow_nonneg ha m]
                · rw [max_eq_left hba]; linarith [pow_nonneg hb m]
        calc (∑ i : s, Y i.1 (g i)) ^ (m + 1)
            = (∑ i : s, Y i.1 (g i)) * (∑ j : s, Y j.1 (g j)) ^ m := by rw [pow_succ']
          _ = ∑ i : s, Y i.1 (g i) * (∑ j : s, Y j.1 (g j)) ^ m := by rw [Finset.sum_mul]
          _ ≤ ∑ i : s, Y i.1 (g i) *
                ((2 : ℝ) ^ m * (Y i.1 (g i) ^ m +
                  (∑ j ∈ (Finset.univ : Finset s).erase i, Y j.1 (g j)) ^ m)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [hS i]
              exact mul_le_mul_of_nonneg_left
                (hpow_le _ _ (hY i.1 i.2 (g i))
                  (Finset.sum_nonneg fun j _ ↦ hY j.1 j.2 (g j)))
                (hY i.1 i.2 (g i))
          _ = (2 : ℝ) ^ m * (∑ i : s, Y i.1 (g i) ^ (m + 1)) +
                (2 : ℝ) ^ m * ∑ i : s, Y i.1 (g i) *
                  (∑ j ∈ (Finset.univ : Finset s).erase i, Y j.1 (g j)) ^ m := by
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [pow_succ']; ring
      have havg_peel :
          finAvg (fun g : (i : s) → G i ↦ (∑ i : s, Y i.1 (g i)) ^ (m + 1)) ≤
            (2 : ℝ) ^ m * Mm1 +
              (2 : ℝ) ^ m * M₁ * finAvg (fun g : (i : s) → G i ↦ (∑ j : s, Y j.1 (g j)) ^ m) := by
        refine (finAvg_mono hpt).trans ?_
        rw [finAvg_add, finAvg_mul_const, finAvg_mul_const, finAvg_sum, finAvg_sum]
        have hterm1 : ∑ i : s, finAvg (fun g : (i : s) → G i ↦ Y i.1 (g i) ^ (m + 1)) = Mm1 := by
          rw [show Mm1 = ∑ i : s, finAvg (fun x : G i.1 ↦ Y i.1 x ^ (m + 1)) from
            (Finset.sum_attach s _).symm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 := finAvg_pi_mul_indep (s := s) (G := G) i.2
            (fun x : G i.1 ↦ Y i.1 x ^ (m + 1)) (fun _ ↦ 1) (fun _ _ _ ↦ rfl)
          simpa [finAvg_const] using h1
        have hterm2 :
            ∑ i : s, finAvg (fun g : (i : s) → G i ↦
              Y i.1 (g i) * (∑ j ∈ (Finset.univ : Finset s).erase i, Y j.1 (g j)) ^ m) ≤
            M₁ * finAvg (fun g : (i : s) → G i ↦ (∑ j : s, Y j.1 (g j)) ^ m) := by
          rw [show M₁ = ∑ i : s, finAvg (Y i.1) from (Finset.sum_attach s _).symm, Finset.sum_mul]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hind := finAvg_pi_mul_indep (s := s) (G := G) i.2 (Y i.1)
            (fun g ↦ (∑ j ∈ (Finset.univ : Finset s).erase i, Y j.1 (g j)) ^ m)
            (fun g₁ g₂ hEq ↦ by
              congr 1
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hne : j.1 ≠ i.1 := fun h ↦
                (Finset.mem_erase.mp hj).1 (Subtype.ext h)
              rw [hEq j hne])
          rw [hind]
          refine mul_le_mul_of_nonneg_left (finAvg_mono fun g ↦ ?_) (finAvg_nonneg (hY i.1 i.2))
          exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hY j.1 j.2 (g j))
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              fun j _ _ ↦ hY j.1 j.2 (g j)) m
        rw [hterm1]
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
        nlinarith
      -- Elementary bound `M₁ * Mm ≤ M₁^(m+1) + Mm1` via `M * y^m ≤ M^m * y + y^(m+1)`
      have hM₁Mm : M₁ * Mm ≤ M₁ ^ (m + 1) + Mm1 := by
        have hpt_y : ∀ (y : ℝ), 0 ≤ y → M₁ * y ^ m ≤ M₁ ^ m * y + y ^ (m + 1) := by
          intro y hy
          rcases le_total y M₁ with hle | hle
          · have hpow : y ^ (m - 1) ≤ M₁ ^ (m - 1) := pow_le_pow_left₀ hy hle _
            have h1 : M₁ * y ^ m ≤ M₁ ^ m * y := by
              calc M₁ * y ^ m = M₁ * (y * y ^ (m - 1)) := by
                    rw [← pow_succ', Nat.sub_add_cancel hm1]
                _ ≤ M₁ * (y * M₁ ^ (m - 1)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hy) hM₁_nn
                _ = (M₁ * M₁ ^ (m - 1)) * y := by ring
                _ = M₁ ^ m * y := by rw [← pow_succ', Nat.sub_add_cancel hm1]
            linarith [pow_nonneg hy (m + 1)]
          · have h2 : M₁ * y ^ m ≤ y ^ (m + 1) := by
              calc M₁ * y ^ m ≤ y * y ^ m := mul_le_mul_of_nonneg_right hle (pow_nonneg hy m)
                _ = y ^ (m + 1) := (pow_succ' y m).symm
            linarith [mul_nonneg (pow_nonneg hM₁_nn m) hy]
        calc M₁ * Mm
            = ∑ i ∈ s, finAvg (fun x : G i ↦ M₁ * Y i x ^ m) := by
              dsimp only [Mm]; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i _ ↦ (finAvg_mul_const _ _).symm
          _ ≤ ∑ i ∈ s, finAvg (fun x : G i ↦ M₁ ^ m * Y i x + Y i x ^ (m + 1)) :=
              Finset.sum_le_sum fun i hi ↦ finAvg_mono fun x ↦ hpt_y (Y i x) (hY i hi x)
          _ = ∑ i ∈ s, (M₁ ^ m * finAvg (Y i) + finAvg (fun x : G i ↦ Y i x ^ (m + 1))) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [finAvg_add, finAvg_mul_const]
          _ = M₁ ^ m * M₁ + Mm1 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ = M₁ ^ (m + 1) + Mm1 := by rw [← pow_succ]
      have hCnn : (0 : ℝ) ≤ (rosenthalConst m : ℝ) := NNReal.coe_nonneg _
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
      have hMm1_nn : 0 ≤ Mm1 :=
        Finset.sum_nonneg fun i hi ↦ finAvg_nonneg fun x ↦ pow_nonneg (hY i hi x) _
      have hM₁p_nn : 0 ≤ M₁ ^ (m + 1) := pow_nonneg hM₁_nn _
      calc finAvg (fun g : (i : s) → G i ↦ (∑ i : s, Y i.1 (g i)) ^ (m + 1))
          ≤ (2 : ℝ) ^ m * Mm1 +
              (2 : ℝ) ^ m * M₁ * ((rosenthalConst m : ℝ) * (M₁ ^ m + Mm)) := by
            refine havg_peel.trans ?_
            gcongr
        _ = (2 : ℝ) ^ m * Mm1 +
              (2 : ℝ) ^ m * (rosenthalConst m : ℝ) * (M₁ ^ (m + 1) + M₁ * Mm) := by
            rw [pow_succ']; ring
        _ ≤ (2 : ℝ) ^ m * Mm1 +
              (2 : ℝ) ^ m * (rosenthalConst m : ℝ) * (M₁ ^ (m + 1) + (M₁ ^ (m + 1) + Mm1)) := by
            gcongr
        _ ≤ ((2 : ℝ) ^ (m + 1) * ((rosenthalConst m : ℝ) + 1)) * (M₁ ^ (m + 1) + Mm1) := by
            have h2p : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := pow_succ' 2 m
            rw [h2p]
            nlinarith [mul_nonneg h2nn hM₁p_nn, mul_nonneg h2nn hMm1_nn,
              mul_nonneg (mul_nonneg h2nn hCnn) hMm1_nn]
        _ = (rosenthalConst (m + 1) : ℝ) * (M₁ ^ (m + 1) + Mm1) := by
            simp only [rosenthalConst, hm_def, NNReal.coe_mul, NNReal.coe_pow,
              NNReal.coe_add, NNReal.coe_ofNat, NNReal.coe_one]

/-- Uniform average of `f : (∀ p, G p) → ℝ` over the coordinates `p ∈ A`, holding coordinates
outside `A` equal to `base`. -/
noncomputable def finAvgOn {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (A : Finset ℕ) (base : ∀ p, G p) (f : (∀ p, G p) → ℝ) : ℝ :=
  finAvg fun gA : (p : A) → G p.1 ↦ f (fun p ↦ if h : p ∈ A then gA ⟨p, h⟩ else base p)

lemma finAvgOn_def {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (A : Finset ℕ) (base : ∀ p, G p) (f : (∀ p, G p) → ℝ) :
    finAvgOn A base f =
      finAvg fun gA : (p : A) → G p.1 ↦ f (fun p ↦ if h : p ∈ A then gA ⟨p, h⟩ else base p) := rfl

lemma finAvgOn_nonneg {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (A : Finset ℕ) (base : ∀ p, G p) {f : (∀ p, G p) → ℝ} (hf : ∀ g, 0 ≤ f g) :
    0 ≤ finAvgOn A base f :=
  finAvg_nonneg fun _ ↦ hf _

lemma finAvgOn_mono {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (A : Finset ℕ) (base : ∀ p, G p) {f₁ f₂ : (∀ p, G p) → ℝ} (h : ∀ g, f₁ g ≤ f₂ g) :
    finAvgOn A base f₁ ≤ finAvgOn A base f₂ :=
  finAvg_mono fun _ ↦ h _

lemma finAvgOn_add {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (A : Finset ℕ) (base : ∀ p, G p) (f₁ f₂ : (∀ p, G p) → ℝ) :
    finAvgOn A base (fun g ↦ f₁ g + f₂ g) = finAvgOn A base f₁ + finAvgOn A base f₂ :=
  finAvg_add _ _

lemma finAvgOn_mul_const {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (A : Finset ℕ) (base : ∀ p, G p) (c : ℝ) (f : (∀ p, G p) → ℝ) :
    finAvgOn A base (fun g ↦ c * f g) = c * finAvgOn A base f :=
  finAvg_mul_const _ _

lemma finAvgOn_sum {β : Type*} {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (A : Finset ℕ) (base : ∀ p, G p) (s : Finset β) (f : β → (∀ p, G p) → ℝ) :
    finAvgOn A base (fun g ↦ ∑ b ∈ s, f b g) = ∑ b ∈ s, finAvgOn A base (f b) :=
  finAvg_sum _ _

lemma finAvgOn_const {G : ℕ → Type*} [∀ p, Fintype (G p)] [∀ p, Nonempty (G p)]
    (A : Finset ℕ) (base : ∀ p, G p) (c : ℝ) :
    finAvgOn A base (fun _ ↦ c) = c :=
  finAvg_const _

lemma finAvgOn_empty {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (base : ∀ p, G p) (f : (∀ p, G p) → ℝ) :
    finAvgOn ∅ base f = f base := by
  have hcard : Fintype.card ((p : (∅ : Finset ℕ)) → G p.1) = 1 := Fintype.card_unique
  simp only [finAvgOn, finAvg_def, hcard, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
    Finset.sum_singleton]
  congr 1

lemma finAvgOn_congr_of_dep {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (A : Finset ℕ) {base₁ base₂ : ∀ p, G p} {f : (∀ p, G p) → ℝ}
    (hdep : ∀ g₁ g₂, (∀ p ∈ A, g₁ p = g₂ p) → f g₁ = f g₂) :
    finAvgOn A base₁ f = finAvgOn A base₂ f := by
  simp only [finAvgOn, finAvg_def]
  congr 1
  refine Finset.sum_congr rfl fun gA _ ↦ hdep _ _ fun p hp ↦ by simp [hp]

lemma finAvgOn_union {G : ℕ → Type*} [∀ p, Fintype (G p)]
    {A B : Finset ℕ} (hdisj : Disjoint A B) (base : ∀ p, G p) (f : (∀ p, G p) → ℝ) :
    finAvgOn (A ∪ B) base f = finAvgOn A base (fun g ↦ finAvgOn B g f) := by
  let e : ((p : (A ∪ B : Finset ℕ)) → G p.1) ≃ ((p : A) → G p.1) × ((p : B) → G p.1) :=
    { toFun := fun g ↦ (fun ⟨p, hp⟩ ↦ g ⟨p, Finset.mem_union_left B hp⟩,
        fun ⟨p, hp⟩ ↦ g ⟨p, Finset.mem_union_right A hp⟩)
      invFun := fun ⟨gA, gB⟩ ⟨p, hp⟩ ↦
        if h : p ∈ A then gA ⟨p, h⟩
        else gB ⟨p, (Finset.mem_union.mp hp).resolve_left h⟩
      left_inv := fun g ↦ by
        funext ⟨p, hp⟩
        by_cases h : p ∈ A <;> simp [h]
      right_inv := fun ⟨gA, gB⟩ ↦ by
        ext ⟨p, hp⟩
        · simp [hp]
        · have hnot : p ∉ A := Finset.disjoint_right.mp hdisj hp
          simp [hnot] }
  have hcard : Fintype.card ((p : (A ∪ B : Finset ℕ)) → G p.1) =
      Fintype.card ((p : A) → G p.1) * Fintype.card ((p : B) → G p.1) :=
    (Fintype.card_congr e).trans (Fintype.card_prod _ _)
  simp only [finAvgOn, finAvg_def, hcard, Nat.cast_mul, mul_inv]
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hpt : ∀ (gA : (p : A) → G p.1) (gB : (p : B) → G p.1),
      (fun p ↦ if h : p ∈ A ∪ B then e.symm (gA, gB) ⟨p, h⟩ else base p) =
      (fun p ↦ if h : p ∈ B then gB ⟨p, h⟩ else if h' : p ∈ A then gA ⟨p, h'⟩ else base p) := by
    intro gA gB
    funext p
    by_cases hB : p ∈ B
    · have hnotA : p ∉ A := Finset.disjoint_right.mp hdisj hB
      simp [e, hB, hnotA]
    · by_cases hA : p ∈ A
      · simp [e, hA, hB]
      · simp [hA, hB]
  simp_rw [hpt, ← Finset.mul_sum]
  ring

lemma finAvgOn_comm {G : ℕ → Type*} [∀ p, Fintype (G p)]
    {A B : Finset ℕ} (hdisj : Disjoint A B) (base : ∀ p, G p) (f : (∀ p, G p) → ℝ) :
    finAvgOn A base (fun g ↦ finAvgOn B g f) = finAvgOn B base (fun g ↦ finAvgOn A g f) := by
  rw [← finAvgOn_union hdisj, Finset.union_comm, finAvgOn_union hdisj.symm]

lemma finAvgOn_of_disjoint_dep {G : ℕ → Type*} [∀ p, Fintype (G p)] [∀ p, Nonempty (G p)]
    {A S : Finset ℕ} (hdisj : Disjoint A S) (base : ∀ p, G p) {f : (∀ p, G p) → ℝ}
    (hdep : ∀ g₁ g₂, (∀ p ∈ S, g₁ p = g₂ p) → f g₁ = f g₂) :
    finAvgOn A base f = f base := by
  have hconst : ∀ gA : (p : A) → G p.1,
      f (fun p ↦ if h : p ∈ A then gA ⟨p, h⟩ else base p) = f base := fun gA ↦
    hdep _ _ fun p hp ↦ by
      have hnotA : p ∉ A := Finset.disjoint_right.mp hdisj hp
      simp [hnotA]
  simp only [finAvgOn, hconst, finAvg_const]

lemma finAvgOn_singleton {G : ℕ → Type*} [∀ p, Fintype (G p)]
    (p₀ : ℕ) (base : ∀ p, G p) (f : (∀ p, G p) → ℝ) :
    finAvgOn {p₀} base f = finAvg (fun x : G p₀ ↦ f (Function.update base p₀ x)) := by
  let e : ((p : ({p₀} : Finset ℕ)) → G p.1) ≃ G p₀ :=
    { toFun := fun g ↦ g ⟨p₀, Finset.mem_singleton_self p₀⟩
      invFun := fun x ⟨p, hp⟩ ↦ (Finset.mem_singleton.mp hp).symm ▸ x
      left_inv := fun g ↦ by
        funext ⟨p, hp⟩
        obtain rfl := Finset.mem_singleton.mp hp
        rfl
      right_inv := fun x ↦ rfl }
  have hcard : Fintype.card ((p : ({p₀} : Finset ℕ)) → G p.1) = Fintype.card (G p₀) :=
    Fintype.card_congr e
  simp only [finAvgOn, finAvg_def, hcard]
  congr 1
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  congr 1
  funext p
  by_cases hp : p = p₀
  · subst hp; simp [e]
  · simp [hp]

/-- Multilinear peeling over `k` disjoint blocks `blocks : Fin k → Finset ℕ` inside `P`. -/
private lemma multilinear_ustat_pow_le {G : ℕ → Type*}
    [∀ p, Fintype (G p)] [∀ p, Nonempty (G p)]
    {r : ℕ} (hr : 1 ≤ r) :
    ∀ (k : ℕ) (P : Finset ℕ) (blocks : Fin k → Finset ℕ),
      (∀ a, blocks a ⊆ P) →
      (∀ a b, a ≠ b → Disjoint (blocks a) (blocks b)) →
      ∀ (Y : Finset ℕ → (∀ p, G p) → ℝ),
        (∀ S g, 0 ≤ Y S g) →
        (∀ S g₁ g₂, (∀ p ∈ S, g₁ p = g₂ p) → Y S g₁ = Y S g₂) →
        ∀ (base : ∀ p, G p),
          finAvgOn P base (fun g ↦
            (∑ c ∈ Fintype.piFinset blocks, Y (Finset.univ.image c) g) ^ r) ≤
          (rosenthalConst r : ℝ) ^ k *
            ∑ j ∈ Finset.range (k + 1),
              ∑ A ∈ P.powersetCard j,
                finAvgOn A base (fun g ↦
                  (∑ B ∈ (P \ A).powersetCard (k - j),
                    finAvgOn B g (Y (A ∪ B))) ^ r) := by
  classical
  intro k
  induction k with
  | zero =>
    intro P blocks _ _ Y _ hY_dep base
    have hpi : Fintype.piFinset blocks = {Fin.elim0} := by
      ext c
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ a ↦ a.elim0⟩
    have himg : (Finset.univ : Finset (Fin 0)).image (Fin.elim0 : Fin 0 → ℕ) = ∅ := by simp
    have hconst : finAvgOn P base (fun g ↦ Y ∅ g ^ r) = Y ∅ base ^ r :=
      finAvgOn_of_disjoint_dep (Finset.disjoint_empty_right P) base
        fun g₁ g₂ _ ↦ by rw [hY_dep ∅ g₁ g₂ (fun _ h ↦ absurd h (Finset.notMem_empty _))]
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.sum_singleton,
      Finset.powersetCard_zero, Finset.sum_singleton, Nat.sub_zero, Finset.powersetCard_zero]
    simp only [hpi, Finset.sum_singleton, himg, Finset.empty_union, finAvgOn_empty, pow_zero,
      one_mul, hconst, le_refl]
  | succ k ih =>
    intro P blocks hsub hdisj Y hY hY_dep base
    let P₀ : Finset ℕ := blocks 0
    let P' : Finset ℕ := P \ P₀
    let blocks' : Fin k → Finset ℕ := fun a ↦ blocks a.succ
    have hP₀P : P₀ ⊆ P := hsub 0
    have hdisj_P₀ : Disjoint P₀ P' := Finset.disjoint_sdiff
    have hunion : P₀ ∪ P' = P := Finset.union_sdiff_of_subset hP₀P
    have hsub' : ∀ a : Fin k, blocks' a ⊆ P' := fun a p hp ↦
      Finset.mem_sdiff.mpr ⟨hsub a.succ hp,
        Finset.disjoint_right.mp (hdisj 0 a.succ (Fin.succ_ne_zero a).symm) hp⟩
    have hdisj' : ∀ a b : Fin k, a ≠ b → Disjoint (blocks' a) (blocks' b) :=
      fun a b hab ↦ hdisj a.succ b.succ (fun h ↦ hab (Fin.succ_injective _ h))
    -- Factor `Fintype.piFinset blocks` into `p₀ ∈ P₀` and `c' ∈ Fintype.piFinset blocks'`
    have hsum_split : ∀ g : ∀ p, G p,
        ∑ c ∈ Fintype.piFinset blocks, Y (Finset.univ.image c) g =
          ∑ p₀ ∈ P₀, ∑ c' ∈ Fintype.piFinset blocks',
            Y (insert p₀ (Finset.univ.image c')) g := by
      intro g
      rw [← Finset.sum_product']
      refine Finset.sum_bij (fun c _ ↦ (c 0, fun a : Fin k ↦ c a.succ)) ?_ ?_ ?_ ?_
      · intro c hc
        rw [Fintype.mem_piFinset] at hc
        exact Finset.mem_product.mpr ⟨hc 0, Fintype.mem_piFinset.mpr fun a ↦ hc a.succ⟩
      · intro c₁ _ c₂ _ h
        simp only [Prod.mk.injEq] at h
        funext a
        exact Fin.cases h.1 (fun b ↦ congrFun h.2 b) a
      · intro ⟨p₀, c'⟩ hpc
        rw [Finset.mem_product] at hpc
        have hc' := Fintype.mem_piFinset.mp hpc.2
        refine ⟨Fin.cons p₀ c', Fintype.mem_piFinset.mpr fun a ↦
          Fin.cases hpc.1 hc' a, ?_⟩
        ext <;> simp
      · intro c _
        congr 1
        ext q
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨a, rfl⟩
          exact Fin.cases (Or.inl rfl) (fun b ↦ Or.inr ⟨b, rfl⟩) a
        · rintro (rfl | ⟨b, rfl⟩)
          · exact ⟨0, rfl⟩
          · exact ⟨b.succ, rfl⟩
    -- Split `finAvgOn P` into `finAvgOn P'` outside and `finAvgOn P₀` inside
    rw [← hunion, finAvgOn_union hdisj_P₀, finAvgOn_comm hdisj_P₀]
    -- Apply `rosenthal_nonneg_pow_le` in `P₀` for each fixed `g`
    have hpeel : ∀ g : ∀ p, G p,
        finAvgOn P₀ g (fun g' ↦
          (∑ c ∈ Fintype.piFinset blocks, Y (Finset.univ.image c) g') ^ r) ≤
        (rosenthalConst r : ℝ) *
          ((∑ p₀ ∈ P₀, finAvgOn {p₀} g (fun g' ↦
              ∑ c' ∈ Fintype.piFinset blocks',
                Y (insert p₀ (Finset.univ.image c')) g')) ^ r +
           ∑ p₀ ∈ P₀, finAvgOn {p₀} g (fun g' ↦
              (∑ c' ∈ Fintype.piFinset blocks',
                Y (insert p₀ (Finset.univ.image c')) g') ^ r)) := by
      intro g
      let U : (p₀ : ℕ) → G p₀ → ℝ := fun p₀ x ↦
        ∑ c' ∈ Fintype.piFinset blocks',
          Y (insert p₀ (Finset.univ.image c')) (Function.update g p₀ x)
      have hU_nn : ∀ p₀ ∈ P₀, ∀ x : G p₀, 0 ≤ U p₀ x := fun p₀ _ x ↦
        Finset.sum_nonneg fun c' _ ↦ hY _ _
      have hros := rosenthal_nonneg_pow_le P₀ hU_nn hr
      -- Identify LHS of `hros` with `finAvgOn P₀ g ...`
      have hlhs :
          finAvgOn P₀ g (fun g' ↦
            (∑ c ∈ Fintype.piFinset blocks, Y (Finset.univ.image c) g') ^ r) =
          finAvg (fun g₀ : (p : P₀) → G p.1 ↦ (∑ p₀ : P₀, U p₀.1 (g₀ p₀)) ^ r) := by
        simp only [finAvgOn]
        congr 1
        funext g₀
        rw [hsum_split]
        congr 1
        rw [← Finset.sum_attach P₀]
        refine Finset.sum_congr rfl fun p₀ _ ↦ Finset.sum_congr rfl fun c' hc' ↦ ?_
        refine hY_dep _ _ _ fun q hq ↦ ?_
        rcases Finset.mem_insert.mp hq with rfl | hqc'
        · simp [p₀.2]
        · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hqc'
          have hnotP₀ : c' a ∉ P₀ :=
            Finset.disjoint_right.mp hdisj_P₀ (hsub' a (Fintype.mem_piFinset.mp hc' a))
          have hne : c' a ≠ p₀.1 := fun h ↦ hnotP₀ (h ▸ p₀.2)
          simp [hnotP₀, hne]
      rw [hlhs]
      refine hros.trans (le_of_eq ?_)
      congr 1
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
        rw [finAvgOn_singleton]
      · refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
        rw [finAvgOn_singleton]
    -- Integrate `hpeel` over `P'` and apply the induction hypothesis to both terms
    have hsplit_avg :
        finAvgOn P' base (fun g ↦ finAvgOn P₀ g (fun g' ↦
          (∑ c ∈ Fintype.piFinset blocks, Y (Finset.univ.image c) g') ^ r)) ≤
        (rosenthalConst r : ℝ) *
          (finAvgOn P' base (fun g ↦
              (∑ c' ∈ Fintype.piFinset blocks',
                ∑ p₀ ∈ P₀, finAvgOn {p₀} g (Y (insert p₀ (Finset.univ.image c')))) ^ r) +
           ∑ p₀ ∈ P₀, finAvgOn {p₀} base (fun g₀ ↦
              finAvgOn P' g₀ (fun g ↦
                (∑ c' ∈ Fintype.piFinset blocks',
                  Y (insert p₀ (Finset.univ.image c')) g) ^ r))) := by
      refine (finAvgOn_mono P' base hpeel).trans (le_of_eq ?_)
      rw [finAvgOn_mul_const, finAvgOn_add]
      congr 1
      congr 1
      · refine congrArg (finAvgOn P' base) (funext fun g ↦ congrArg (· ^ r) ?_)
        simp_rw [finAvgOn_sum]
        exact Finset.sum_comm
      · rw [finAvgOn_sum]
        refine Finset.sum_congr rfl fun p₀ hp₀ ↦ ?_
        exact finAvgOn_comm (Finset.disjoint_singleton_right.mpr
          (Finset.disjoint_left.mp hdisj_P₀ hp₀)) base _
    -- Bound Term 1 by IH applied to `Y₁ S g := ∑ p₀ ∈ P₀, finAvgOn {p₀} g (Y (insert p₀ S))`
    let Y₁ : Finset ℕ → (∀ p, G p) → ℝ := fun S g ↦
      ∑ p₀ ∈ P₀, finAvgOn {p₀} g (Y (insert p₀ S))
    have hY₁_nn : ∀ S g, 0 ≤ Y₁ S g := fun S g ↦
      Finset.sum_nonneg fun p₀ _ ↦ finAvgOn_nonneg _ _ (hY _)
    have hY₁_dep : ∀ S g₁ g₂, (∀ p ∈ S, g₁ p = g₂ p) → Y₁ S g₁ = Y₁ S g₂ := by
      intro S g₁ g₂ hEq
      refine Finset.sum_congr rfl fun p₀ _ ↦ ?_
      simp only [finAvgOn_singleton, finAvg_def]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ hY_dep _ _ _ fun q hq ↦ ?_
      rcases Finset.mem_insert.mp hq with rfl | hqS
      · simp
      · by_cases hqp : q = p₀
        · subst hqp; simp
        · simp [hqp, hEq q hqS]
    have hterm1 :
        finAvgOn P' base (fun g ↦ (∑ c' ∈ Fintype.piFinset blocks',
            Y₁ (Finset.univ.image c') g) ^ r) ≤
        (rosenthalConst r : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1),
            ∑ A ∈ P'.powersetCard j,
              finAvgOn A base (fun g ↦
                (∑ B ∈ (P \ A).powersetCard (k + 1 - j),
                  finAvgOn B g (Y (A ∪ B))) ^ r) := by
      refine (ih P' blocks' hsub' hdisj' Y₁ hY₁_nn hY₁_dep base).trans ?_
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj ↦
        Finset.sum_le_sum fun A hA ↦ finAvgOn_mono A base fun g ↦
          pow_le_pow_left₀ (Finset.sum_nonneg fun B _ ↦ finAvgOn_nonneg _ _ (hY₁_nn _)) ?_ r)
        (pow_nonneg (NNReal.coe_nonneg _) _)
      have hAP' : A ⊆ P' := (Finset.mem_powersetCard.mp hA).1
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      -- Each `(B, p₀)` with `B ∈ (P' \ A).powersetCard (k - j)` and `p₀ ∈ P₀` gives a distinct
      -- `insert p₀ B ∈ (P \ A).powersetCard (k + 1 - j)`
      have hinner :
          ∑ B ∈ (P' \ A).powersetCard (k - j), finAvgOn B g (Y₁ (A ∪ B)) =
            ∑ x ∈ ((P' \ A).powersetCard (k - j)) ×ˢ P₀,
              finAvgOn (insert x.2 x.1) g (Y (A ∪ insert x.2 x.1)) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        have hBP' : B ⊆ P' :=
          (Finset.mem_powersetCard.mp hB).1.trans Finset.sdiff_subset
        dsimp only [Y₁]
        rw [finAvgOn_sum]
        refine Finset.sum_congr rfl fun p₀ hp₀ ↦ ?_
        have hdisj_Bp : Disjoint B {p₀} :=
          Finset.disjoint_singleton_right.mpr fun h ↦
            Finset.disjoint_left.mp hdisj_P₀ hp₀ (hBP' h)
        rw [← finAvgOn_union hdisj_Bp, Finset.union_singleton]
        congr 2
        ext q; simp only [Finset.mem_insert, Finset.mem_union]; tauto
      rw [hinner]
      have hinj : Set.InjOn (fun x : Finset ℕ × ℕ ↦ insert x.2 x.1)
          ((((P' \ A).powersetCard (k - j)) ×ˢ P₀ : Finset _) : Set _) := by
        intro ⟨B₁, p₁⟩ h₁ ⟨B₂, p₂⟩ h₂ hEq
        dsimp only at hEq
        simp only [Finset.mem_coe, Finset.mem_product] at h₁ h₂
        have hB₁P' : B₁ ⊆ P' := (Finset.mem_powersetCard.mp h₁.1).1.trans Finset.sdiff_subset
        have hB₂P' : B₂ ⊆ P' := (Finset.mem_powersetCard.mp h₂.1).1.trans Finset.sdiff_subset
        have hp₁_in : p₁ ∈ insert p₂ B₂ := hEq ▸ Finset.mem_insert_self p₁ B₁
        have hp₁_notB₂ : p₁ ∉ B₂ := fun h ↦ Finset.disjoint_left.mp hdisj_P₀ h₁.2 (hB₂P' h)
        have hpEq : p₁ = p₂ := (Finset.mem_insert.mp hp₁_in).resolve_right hp₁_notB₂
        subst hpEq
        have hp₁_notB₁ : p₁ ∉ B₁ := fun h ↦ Finset.disjoint_left.mp hdisj_P₀ h₁.2 (hB₁P' h)
        have hBEq : B₁ = B₂ := by
          have := congrArg (fun S : Finset ℕ ↦ S.erase p₁) hEq
          simpa [Finset.erase_insert hp₁_notB₁, Finset.erase_insert hp₁_notB₂] using this
        exact Prod.ext hBEq rfl
      have hmaps : (((P' \ A).powersetCard (k - j)) ×ˢ P₀).image
          (fun x : Finset ℕ × ℕ ↦ insert x.2 x.1) ⊆ (P \ A).powersetCard (k + 1 - j) := by
        intro S hS
        obtain ⟨⟨B, p₀⟩, hBp, rfl⟩ := Finset.mem_image.mp hS
        rw [Finset.mem_product] at hBp
        have hBm := Finset.mem_powersetCard.mp hBp.1
        have hBP' : B ⊆ P' := hBm.1.trans Finset.sdiff_subset
        have hp₀_notB : p₀ ∉ B := fun h ↦ Finset.disjoint_left.mp hdisj_P₀ hBp.2 (hBP' h)
        have hp₀_notA : p₀ ∉ A := fun h ↦ Finset.disjoint_left.mp hdisj_P₀ hBp.2 (hAP' h)
        refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
        · intro q hq
          rcases Finset.mem_insert.mp hq with rfl | hqB
          · exact Finset.mem_sdiff.mpr ⟨hP₀P hBp.2, hp₀_notA⟩
          · have hq' := Finset.mem_sdiff.mp (hBm.1 hqB)
            exact Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hq'.1, hq'.2⟩
        · rw [Finset.card_insert_of_notMem hp₀_notB, hBm.2]
          omega
      rw [← Finset.sum_image (f := fun B ↦ finAvgOn B g (Y (A ∪ B))) hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hmaps
        fun B _ _ ↦ finAvgOn_nonneg _ _ (hY _)
    -- Bound Term 2 by IH applied for each `p₀ ∈ P₀` and fixed `g₀` to
    -- `Y₂ S g := Y (insert p₀ S) (Function.update g p₀ (g₀ p₀))`
    have hterm2 :
        ∑ p₀ ∈ P₀, finAvgOn {p₀} base (fun g₀ ↦
          finAvgOn P' g₀ (fun g ↦
            (∑ c' ∈ Fintype.piFinset blocks', Y (insert p₀ (Finset.univ.image c')) g) ^ r)) ≤
        (rosenthalConst r : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1),
            ∑ A ∈ (P.powersetCard (j + 1)).filter (fun A ↦ (A ∩ P₀).card = 1),
              finAvgOn A base (fun g ↦
                (∑ B ∈ (P \ A).powersetCard (k - j),
                  finAvgOn B g (Y (A ∪ B))) ^ r) := by
      have hstep : ∀ p₀ ∈ P₀,
          finAvgOn {p₀} base (fun g₀ ↦
            finAvgOn P' g₀ (fun g ↦
              (∑ c' ∈ Fintype.piFinset blocks', Y (insert p₀ (Finset.univ.image c')) g) ^ r)) ≤
          (rosenthalConst r : ℝ) ^ k *
            ∑ j ∈ Finset.range (k + 1),
              ∑ A' ∈ P'.powersetCard j,
                finAvgOn (insert p₀ A') base (fun g ↦
                  (∑ B ∈ (P \ insert p₀ A').powersetCard (k - j),
                    finAvgOn B g (Y (insert p₀ A' ∪ B))) ^ r) := by
        intro p₀ hp₀
        have hp₀_notP' : p₀ ∉ P' := Finset.disjoint_left.mp hdisj_P₀ hp₀
        have hinner_g₀ : ∀ g₀ : ∀ p, G p,
            finAvgOn P' g₀ (fun g ↦
              (∑ c' ∈ Fintype.piFinset blocks', Y (insert p₀ (Finset.univ.image c')) g) ^ r) ≤
            (rosenthalConst r : ℝ) ^ k *
              ∑ j ∈ Finset.range (k + 1),
                ∑ A' ∈ P'.powersetCard j,
                  finAvgOn A' g₀ (fun g ↦
                    (∑ B ∈ (P \ insert p₀ A').powersetCard (k - j),
                      finAvgOn B g (Y (insert p₀ A' ∪ B))) ^ r) := by
          intro g₀
          let Y₂ : Finset ℕ → (∀ p, G p) → ℝ := fun S g ↦
            Y (insert p₀ S) (Function.update g p₀ (g₀ p₀))
          have hY₂_nn : ∀ S g, 0 ≤ Y₂ S g := fun S g ↦ hY _ _
          have hY₂_dep : ∀ S g₁ g₂, (∀ p ∈ S, g₁ p = g₂ p) → Y₂ S g₁ = Y₂ S g₂ := by
            intro S g₁ g₂ hEq
            refine hY_dep _ _ _ fun q hq ↦ ?_
            rcases Finset.mem_insert.mp hq with rfl | hqS
            · simp
            · by_cases hqp : q = p₀
              · subst hqp; simp
              · simp [hqp, hEq q hqS]
          have hEqLHS :
              finAvgOn P' g₀ (fun g ↦
                (∑ c' ∈ Fintype.piFinset blocks', Y (insert p₀ (Finset.univ.image c')) g) ^ r) =
              finAvgOn P' g₀ (fun g ↦
                (∑ c' ∈ Fintype.piFinset blocks', Y₂ (Finset.univ.image c') g) ^ r) := by
            simp only [finAvgOn, finAvg_def]
            congr 1
            refine Finset.sum_congr rfl fun gP' _ ↦ congrArg (· ^ r)
              (Finset.sum_congr rfl fun c' _ ↦ hY_dep _ _ _ fun q _ ↦ ?_)
            by_cases hqp : q = p₀
            · subst hqp; simp [hp₀_notP']
            · simp [hqp]
          rw [hEqLHS]
          refine (ih P' blocks' hsub' hdisj' Y₂ hY₂_nn hY₂_dep g₀).trans ?_
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
            Finset.sum_le_sum fun A' hA' ↦ ?_) (pow_nonneg (NNReal.coe_nonneg _) _)
          have hA'P' : A' ⊆ P' := (Finset.mem_powersetCard.mp hA').1
          have hp₀_notA' : p₀ ∉ A' := fun h ↦ hp₀_notP' (hA'P' h)
          simp only [finAvgOn, finAvg_def]
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun gA' _ ↦
            pow_le_pow_left₀ (Finset.sum_nonneg fun B _ ↦ finAvgOn_nonneg _ _ (hY₂_nn _)) ?_ r)
            (inv_nonneg.mpr (Nat.cast_nonneg _))
          set g₁ : ∀ p, G p := fun p ↦ if h : p ∈ A' then gA' ⟨p, h⟩ else g₀ p
          have hg₁_p₀ : g₁ p₀ = g₀ p₀ := by simp [g₁, hp₀_notA']
          have hsubB :
              (P' \ A').powersetCard (k - j) ⊆ (P \ insert p₀ A').powersetCard (k - j) := by
            intro B hB
            have hBm := Finset.mem_powersetCard.mp hB
            refine Finset.mem_powersetCard.mpr ⟨fun q hq ↦ ?_, hBm.2⟩
            have hq' := Finset.mem_sdiff.mp (hBm.1 hq)
            refine Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset hq'.1, fun hqins ↦ ?_⟩
            rcases Finset.mem_insert.mp hqins with rfl | hqA'
            · exact hp₀_notP' hq'.1
            · exact hq'.2 hqA'
          refine (Finset.sum_congr rfl fun B hB ↦ ?_).trans_le
            (Finset.sum_le_sum_of_subset_of_nonneg hsubB fun B _ _ ↦ finAvgOn_nonneg _ _ (hY _))
          have hBP' : B ⊆ P' := (Finset.mem_powersetCard.mp hB).1.trans Finset.sdiff_subset
          have hp₀_notB : p₀ ∉ B := fun h ↦ hp₀_notP' (hBP' h)
          simp only [finAvgOn, finAvg_def]
          congr 1
          refine Finset.sum_congr rfl fun gB _ ↦ ?_
          rw [Finset.insert_union]
          refine hY_dep _ _ _ fun q _ ↦ ?_
          by_cases hqp : q = p₀
          · subst hqp; simp [hp₀_notB, hp₀_notA']
          · simp [hqp, g₁]
        refine (finAvgOn_mono {p₀} base hinner_g₀).trans (le_of_eq ?_)
        rw [finAvgOn_mul_const, finAvgOn_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [finAvgOn_sum]
        refine Finset.sum_congr rfl fun A' hA' ↦ ?_
        have hdisj_pA' : Disjoint ({p₀} : Finset ℕ) A' :=
          Finset.disjoint_singleton_left.mpr fun h ↦
            hp₀_notP' ((Finset.mem_powersetCard.mp hA').1 h)
        rw [← finAvgOn_union hdisj_pA', Finset.singleton_union]
      calc ∑ p₀ ∈ P₀, finAvgOn {p₀} base (fun g₀ ↦
              finAvgOn P' g₀ (fun g ↦
                (∑ c' ∈ Fintype.piFinset blocks', Y (insert p₀ (Finset.univ.image c')) g) ^ r))
          ≤ ∑ p₀ ∈ P₀, (rosenthalConst r : ℝ) ^ k *
              ∑ j ∈ Finset.range (k + 1),
                ∑ A' ∈ P'.powersetCard j,
                  finAvgOn (insert p₀ A') base (fun g ↦
                    (∑ B ∈ (P \ insert p₀ A').powersetCard (k - j),
                      finAvgOn B g (Y (insert p₀ A' ∪ B))) ^ r) :=
            Finset.sum_le_sum hstep
        _ = (rosenthalConst r : ℝ) ^ k *
              ∑ j ∈ Finset.range (k + 1),
                ∑ x ∈ P₀ ×ˢ P'.powersetCard j,
                  finAvgOn (insert x.1 x.2) base (fun g ↦
                    (∑ B ∈ (P \ insert x.1 x.2).powersetCard (k - j),
                      finAvgOn B g (Y (insert x.1 x.2 ∪ B))) ^ r) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_product]
        _ = (rosenthalConst r : ℝ) ^ k *
              ∑ j ∈ Finset.range (k + 1),
                ∑ A ∈ (P.powersetCard (j + 1)).filter (fun A ↦ (A ∩ P₀).card = 1),
                  finAvgOn A base (fun g ↦
                    (∑ B ∈ (P \ A).powersetCard (k - j),
                      finAvgOn B g (Y (A ∪ B))) ^ r) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            refine Finset.sum_bij (fun x _ ↦ insert x.1 x.2) ?_ ?_ ?_ ?_
            · intro ⟨p₀, A'⟩ hx
              rw [Finset.mem_product] at hx
              have hA'm := Finset.mem_powersetCard.mp hx.2
              have hp₀_notA' : p₀ ∉ A' := fun h ↦
                Finset.disjoint_left.mp hdisj_P₀ hx.1 (hA'm.1 h)
              refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩
              · intro q hq
                rcases Finset.mem_insert.mp hq with rfl | hqA'
                · exact hP₀P hx.1
                · exact Finset.sdiff_subset (hA'm.1 hqA')
              · rw [Finset.card_insert_of_notMem hp₀_notA', hA'm.2]
              · have hinter : insert p₀ A' ∩ P₀ = {p₀} := by
                  ext q
                  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | hqA', hqP₀⟩
                    · rfl
                    · exact absurd (hA'm.1 hqA') (Finset.disjoint_left.mp hdisj_P₀ hqP₀)
                  · rintro rfl; exact ⟨Or.inl rfl, hx.1⟩
                rw [hinter, Finset.card_singleton]
            · intro ⟨p₁, A₁⟩ h₁ ⟨p₂, A₂⟩ h₂ hEq
              rw [Finset.mem_product] at h₁ h₂
              have hA₁P' : A₁ ⊆ P' := (Finset.mem_powersetCard.mp h₁.2).1
              have hA₂P' : A₂ ⊆ P' := (Finset.mem_powersetCard.mp h₂.2).1
              have hp₁_notA₂ : p₁ ∉ A₂ := fun h ↦
                Finset.disjoint_left.mp hdisj_P₀ h₁.1 (hA₂P' h)
              have hpEq : p₁ = p₂ :=
                (Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_self p₁ A₁)).resolve_right hp₁_notA₂
              subst hpEq
              have hp₁_notA₁ : p₁ ∉ A₁ := fun h ↦
                Finset.disjoint_left.mp hdisj_P₀ h₁.1 (hA₁P' h)
              have hAEq : A₁ = A₂ := by
                have := congrArg (fun S : Finset ℕ ↦ S.erase p₁) hEq
                simpa [Finset.erase_insert hp₁_notA₁, Finset.erase_insert hp₁_notA₂] using this
              exact Prod.ext rfl hAEq
            · intro A hA
              have hAf := Finset.mem_filter.mp hA
              have hAm := Finset.mem_powersetCard.mp hAf.1
              obtain ⟨p₀, hp₀_eq⟩ := Finset.card_eq_one.mp hAf.2
              have hp₀_mem : p₀ ∈ A ∩ P₀ := hp₀_eq ▸ Finset.mem_singleton_self p₀
              have hp₀A : p₀ ∈ A := (Finset.mem_inter.mp hp₀_mem).1
              have hp₀P₀ : p₀ ∈ P₀ := (Finset.mem_inter.mp hp₀_mem).2
              refine ⟨(p₀, A.erase p₀), Finset.mem_product.mpr ⟨hp₀P₀,
                Finset.mem_powersetCard.mpr ⟨fun q hq ↦ ?_, ?_⟩⟩, Finset.insert_erase hp₀A⟩
              · have hqe := Finset.mem_erase.mp hq
                refine Finset.mem_sdiff.mpr ⟨hAm.1 hqe.2, fun hqP₀ ↦ ?_⟩
                have hq_in : q ∈ A ∩ P₀ := Finset.mem_inter.mpr ⟨hqe.2, hqP₀⟩
                rw [hp₀_eq, Finset.mem_singleton] at hq_in
                exact hqe.1 hq_in
              · rw [Finset.card_erase_of_mem hp₀A, hAm.2]; omega
            · intro _ _; rfl
    -- Combine Term 1 (sets A with A ∩ P₀ = ∅) and Term 2 (sets A with (A ∩ P₀).card = 1),
    -- which are disjoint subsets of `P.powersetCard m` for each `m ∈ range (k + 2)`!
    let term (m : ℕ) (A : Finset ℕ) : ℝ :=
      finAvgOn A base (fun g ↦
        (∑ B ∈ (P \ A).powersetCard (k + 1 - m), finAvgOn B g (Y (A ∪ B))) ^ r)
    have hterm_nn : ∀ m A, 0 ≤ term m A := fun m A ↦
      finAvgOn_nonneg _ _ fun g ↦ pow_nonneg
        (Finset.sum_nonneg fun B _ ↦ finAvgOn_nonneg _ _ (hY _)) _
    -- Clean direct `≤` combination of Term 1 (A ∩ P₀ = ∅) and Term 2 ((A ∩ P₀).card = 1)
    have hcombine' :
        (∑ j ∈ Finset.range (k + 1), ∑ A ∈ P'.powersetCard j, term j A) +
        (∑ j ∈ Finset.range (k + 1),
          ∑ A ∈ (P.powersetCard (j + 1)).filter (fun A ↦ (A ∩ P₀).card = 1),
            term (j + 1) A) ≤
        ∑ m ∈ Finset.range (k + 2), ∑ A ∈ P.powersetCard m, term m A := by
      have h1 :
          ∑ j ∈ Finset.range (k + 1), ∑ A ∈ P'.powersetCard j, term j A ≤
            ∑ m ∈ Finset.range (k + 2),
              ∑ A ∈ (P.powersetCard m).filter (fun A ↦ (A ∩ P₀).card = 0), term m A := by
        conv_rhs => rw [Finset.sum_range_succ]
        have hlast : 0 ≤ ∑ A ∈ (P.powersetCard (k + 1)).filter (fun A ↦ (A ∩ P₀).card = 0),
            term (k + 1) A := Finset.sum_nonneg fun _ _ ↦ hterm_nn _ _
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_))
          (le_add_of_nonneg_right hlast)
        congr 1
        ext A
        simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.card_eq_zero,
          ← Finset.disjoint_iff_inter_eq_empty]
        constructor
        · rintro ⟨hAP', hcard⟩
          exact ⟨⟨hAP'.trans Finset.sdiff_subset, hcard⟩,
            Finset.disjoint_left.mpr fun p hpA hpP₀ ↦ (Finset.mem_sdiff.mp (hAP' hpA)).2 hpP₀⟩
        · rintro ⟨⟨hAP, hcard⟩, hdisjA⟩
          exact ⟨fun p hpA ↦ Finset.mem_sdiff.mpr ⟨hAP hpA, Finset.disjoint_left.mp hdisjA hpA⟩,
            hcard⟩
      have h2 :
          ∑ j ∈ Finset.range (k + 1),
            ∑ A ∈ (P.powersetCard (j + 1)).filter (fun A ↦ (A ∩ P₀).card = 1),
              term (j + 1) A ≤
          ∑ m ∈ Finset.range (k + 2),
            ∑ A ∈ (P.powersetCard m).filter (fun A ↦ (A ∩ P₀).card = 1), term m A := by
        conv_rhs => rw [Finset.sum_range_succ']
        have hzero : 0 ≤ ∑ A ∈ (P.powersetCard 0).filter (fun A ↦ (A ∩ P₀).card = 1),
            term 0 A := Finset.sum_nonneg fun _ _ ↦ hterm_nn _ _
        linarith
      calc (∑ j ∈ Finset.range (k + 1), ∑ A ∈ P'.powersetCard j, term j A) +
            (∑ j ∈ Finset.range (k + 1),
              ∑ A ∈ (P.powersetCard (j + 1)).filter (fun A ↦ (A ∩ P₀).card = 1),
                term (j + 1) A)
          ≤ (∑ m ∈ Finset.range (k + 2),
              ∑ A ∈ (P.powersetCard m).filter (fun A ↦ (A ∩ P₀).card = 0), term m A) +
            (∑ m ∈ Finset.range (k + 2),
              ∑ A ∈ (P.powersetCard m).filter (fun A ↦ (A ∩ P₀).card = 1), term m A) :=
            add_le_add h1 h2
        _ = ∑ m ∈ Finset.range (k + 2),
              ((∑ A ∈ (P.powersetCard m).filter (fun A ↦ (A ∩ P₀).card = 0), term m A) +
               (∑ A ∈ (P.powersetCard m).filter (fun A ↦ (A ∩ P₀).card = 1), term m A)) := by
            rw [← Finset.sum_add_distrib]
        _ ≤ ∑ m ∈ Finset.range (k + 2), ∑ A ∈ P.powersetCard m, term m A := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [← Finset.sum_union]
            · exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
                fun A _ _ ↦ hterm_nn m A
            · rw [Finset.disjoint_left]
              intro A h0 h1
              have c0 := (Finset.mem_filter.mp h0).2
              have c1 := (Finset.mem_filter.mp h1).2
              omega
    have hCr_nn : (0 : ℝ) ≤ (rosenthalConst r : ℝ) := NNReal.coe_nonneg _
    have hterm2_eq :
        ∑ j ∈ Finset.range (k + 1),
          ∑ A ∈ (P.powersetCard (j + 1)).filter (fun A ↦ (A ∩ P₀).card = 1),
            finAvgOn A base (fun g ↦
              (∑ B ∈ (P \ A).powersetCard (k - j), finAvgOn B g (Y (A ∪ B))) ^ r) =
        ∑ j ∈ Finset.range (k + 1),
          ∑ A ∈ (P.powersetCard (j + 1)).filter (fun A ↦ (A ∩ P₀).card = 1),
            term (j + 1) A :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun A _ ↦ by
        simp only [term, Nat.add_sub_add_right]
    rw [hterm2_eq] at hterm2
    calc finAvgOn P' base (fun g ↦ finAvgOn P₀ g (fun g' ↦
            (∑ c ∈ Fintype.piFinset blocks, Y (Finset.univ.image c) g') ^ r))
        ≤ (rosenthalConst r : ℝ) *
            ((rosenthalConst r : ℝ) ^ k *
              (∑ j ∈ Finset.range (k + 1), ∑ A ∈ P'.powersetCard j, term j A) +
             (rosenthalConst r : ℝ) ^ k *
              (∑ j ∈ Finset.range (k + 1),
                ∑ A ∈ (P.powersetCard (j + 1)).filter (fun A ↦ (A ∩ P₀).card = 1),
                  term (j + 1) A)) :=
          hsplit_avg.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hCr_nn)
      _ = (rosenthalConst r : ℝ) ^ (k + 1) *
            ((∑ j ∈ Finset.range (k + 1), ∑ A ∈ P'.powersetCard j, term j A) +
             (∑ j ∈ Finset.range (k + 1),
               ∑ A ∈ (P.powersetCard (j + 1)).filter (fun A ↦ (A ∩ P₀).card = 1),
                 term (j + 1) A)) := by
          rw [pow_succ']; ring
      _ ≤ (rosenthalConst r : ℝ) ^ (k + 1) *
            ∑ m ∈ Finset.range (k + 2), ∑ A ∈ P.powersetCard m, term m A :=
          mul_le_mul_of_nonneg_left hcombine' (pow_nonneg hCr_nn _)
      _ = (rosenthalConst r : ℝ) ^ (k + 1) *
            ∑ j ∈ Finset.range (k + 1 + 1),
              ∑ A ∈ (P₀ ∪ P').powersetCard j,
                finAvgOn A base (fun g ↦
                  (∑ B ∈ ((P₀ ∪ P') \ A).powersetCard (k + 1 - j),
                    finAvgOn B g (Y (A ∪ B))) ^ r) := by
          rw [hunion]

/-- **Nonnegative degree-`k` U-statistic `L^r` moment inequality**:
For independent random variables `(g_p)_{p ∈ P}` and nonnegative functions `Y S` depending only
on coordinates in `S` (`|S| = k`),
`𝔼[(∑_{|S|=k} Y_S)^r] ≤ C_U(k, r) * ∑_{j=0}^k ∑_{|A|=j} 𝔼_A[(∑_{|B|=k-j, B ⊆ P\A} 𝔼_B[Y_{A∪B}])^r]`
with `C_U(k, r)` completely independent of `P` and the coordinate spaces `G p`. -/
public theorem ustat_nonneg_pow_le {G : ℕ → Type*}
    [∀ p, Fintype (G p)] [∀ p, Nonempty (G p)]
    (k : ℕ) {r : ℕ} (hr : 1 ≤ r) (P : Finset ℕ)
    {Y : Finset ℕ → (∀ p, G p) → ℝ} (hY : ∀ S g, 0 ≤ Y S g)
    (hY_dep : ∀ S g₁ g₂, (∀ p ∈ S, g₁ p = g₂ p) → Y S g₁ = Y S g₂)
    (base : ∀ p, G p) :
    finAvgOn P base (fun g ↦ (∑ S ∈ P.powersetCard k, Y S g) ^ r) ≤
      (((k : ℝ) ^ k / (k.factorial : ℝ)) ^ r * (rosenthalConst r : ℝ) ^ k) *
        ∑ j ∈ Finset.range (k + 1),
          ∑ A ∈ P.powersetCard j,
            finAvgOn A base (fun g ↦
              (∑ B ∈ (P \ A).powersetCard (k - j), finAvgOn B g (Y (A ∪ B))) ^ r) := by
  classical
  cases k with
  | zero =>
    have hconst : finAvgOn P base (fun g ↦ Y ∅ g ^ r) = Y ∅ base ^ r :=
      finAvgOn_of_disjoint_dep (Finset.disjoint_empty_right P) base
        fun g₁ g₂ _ ↦ by rw [hY_dep ∅ g₁ g₂ (fun _ h ↦ absurd h (Finset.notMem_empty _))]
    rw [show (0 + 1 : ℕ) = 1 from rfl, Finset.range_one, Finset.sum_singleton,
      Finset.powersetCard_zero, Finset.sum_singleton, Nat.sub_zero, Finset.powersetCard_zero]
    simp only [Finset.sum_singleton, Finset.empty_union, finAvgOn_empty, hconst]
    simp
  | succ k' =>
    set k : ℕ := k' + 1 with hk_def
    have hk_pos : 0 < k := by omega
    have hne_fin : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
    -- Average over all colorings `col : (p : P) → Fin k`!
    -- For each fixed `S ∈ P.powersetCard k`, the number of colorings `col` that are injective on
    -- `S` equals `k! * k^(P.card - k)`, so the fraction is `k! / k^k`.
    let colorBlock (col : (p : P) → Fin k) (a : Fin k) : Finset ℕ :=
      P.filter fun p ↦ if h : p ∈ P then col ⟨p, h⟩ = a else False
    have hblock_sub : ∀ col a, colorBlock col a ⊆ P := fun _ _ ↦ Finset.filter_subset _ _
    have hblock_disj : ∀ col a b, a ≠ b → Disjoint (colorBlock col a) (colorBlock col b) := by
      intro col a b hab
      rw [Finset.disjoint_left]
      intro p hpa hpb
      have ha := Finset.mem_filter.mp hpa
      have hb := Finset.mem_filter.mp hpb
      simp only [ha.1, ↓reduceDIte] at ha hb
      exact hab (ha.2.symm.trans hb.2)
    have hcount_color : ∀ S ∈ P.powersetCard k,
        ((Finset.univ : Finset ((p : P) → Fin k)).filter (fun col ↦
          ∃ c ∈ Fintype.piFinset (colorBlock col), Finset.univ.image c = S)).card * k ^ k =
        k.factorial * Fintype.card ((p : P) → Fin k) := by
      intro S hS
      have hSm := Finset.mem_powersetCard.mp hS
      -- A coloring `col` hits `S` across all `k` colors iff `col|_S : S → Fin k` is bijective!
      let goodCol := (Finset.univ : Finset ((p : P) → Fin k)).filter fun col ↦
        ∃ c ∈ Fintype.piFinset (colorBlock col), Finset.univ.image c = S
      have hgood_iff : ∀ col : (p : P) → Fin k,
          col ∈ goodCol ↔ Function.Bijective (fun p : S ↦ col ⟨p.1, hSm.1 p.2⟩) := by
        intro col
        simp only [goodCol, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨c, hc, himg⟩
          have hc_mem := Fintype.mem_piFinset.mp hc
          have hsurj : Function.Surjective (fun p : S ↦ col ⟨p.1, hSm.1 p.2⟩) := by
            intro a
            have hca : c a ∈ S := himg ▸ Finset.mem_image_of_mem c (Finset.mem_univ a)
            refine ⟨⟨c a, hca⟩, ?_⟩
            have hfilt := Finset.mem_filter.mp (hc_mem a)
            simpa [hfilt.1] using hfilt.2
          exact (Fintype.bijective_iff_surjective_and_card _).mpr
            ⟨hsurj, by simp [hSm.2]⟩
        · intro hbij
          let e : S ≃ Fin k := Equiv.ofBijective _ hbij
          refine ⟨fun a ↦ (e.symm a).1, Fintype.mem_piFinset.mpr fun a ↦ ?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨hSm.1 (e.symm a).2, ?_⟩
            simp only [hSm.1 (e.symm a).2, ↓reduceDIte]
            exact e.apply_symm_apply a
          · ext p
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨a, rfl⟩; exact (e.symm a).2
            · intro hp; exact ⟨e ⟨p, hp⟩, congrArg Subtype.val (e.symm_apply_apply ⟨p, hp⟩)⟩
      -- Decompose `col : (p : P) → Fin k` as `(col|_S : S → Fin k, col|_{P \ S} : (P \ S) → Fin k)`
      let splitCol : ((p : P) → Fin k) ≃ ((p : S) → Fin k) × ((p : (P \ S : Finset ℕ)) → Fin k) :=
        { toFun := fun col ↦ (fun p ↦ col ⟨p.1, hSm.1 p.2⟩,
            fun p ↦ col ⟨p.1, (Finset.mem_sdiff.mp p.2).1⟩)
          invFun := fun ⟨cS, cR⟩ ⟨p, hp⟩ ↦
            if h : p ∈ S then cS ⟨p, h⟩ else cR ⟨p, Finset.mem_sdiff.mpr ⟨hp, h⟩⟩
          left_inv := fun col ↦ by
            funext ⟨p, hp⟩; by_cases h : p ∈ S <;> simp [h]
          right_inv := fun ⟨cS, cR⟩ ↦ by
            ext ⟨p, hp⟩
            · simp [hp]
            · simp [(Finset.mem_sdiff.mp hp).2] }
      have hcard_good : goodCol.card =
          k.factorial * Fintype.card ((p : (P \ S : Finset ℕ)) → Fin k) := by
        have hbij_card : ((Finset.univ : Finset ((p : S) → Fin k)).filter
            Function.Bijective).card = k.factorial := by
          have heq : ((Finset.univ : Finset ((p : S) → Fin k)).filter
              Function.Bijective).card = Fintype.card (S ≃ Fin k) := by
            refine Finset.card_bij (fun f hf ↦ Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun f₁ _ f₂ _ h ↦ funext fun x ↦ congrArg (fun e : S ≃ Fin k ↦ e x) h)
              (fun e _ ↦ ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩,
                by ext x; rfl⟩)
          rw [heq, Fintype.card_equiv (Fintype.equivOfCardEq (by simp [hSm.2])),
            Fintype.card_coe, hSm.2]
        rw [← hbij_card, ← Finset.card_univ, ← Finset.card_product]
        refine Finset.card_bij (fun col _ ↦ splitCol col) ?_ ?_ ?_
        · intro col hcol
          rw [Finset.mem_product]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hgood_iff col).mp hcol⟩,
            Finset.mem_univ _⟩
        · intro c₁ _ c₂ _ h; exact splitCol.injective h
        · intro ⟨cS, cR⟩ h
          rw [Finset.mem_product] at h
          refine ⟨splitCol.symm (cS, cR), (hgood_iff _).mpr ?_, splitCol.apply_symm_apply _⟩
          have hEq : (fun p : S ↦ splitCol.symm (cS, cR) ⟨p.1, hSm.1 p.2⟩) = cS := by
            funext p; simp [splitCol, p.2]
          rw [hEq]
          exact (Finset.mem_filter.mp h.1).2
      have hcard_all : Fintype.card ((p : P) → Fin k) =
          k ^ k * Fintype.card ((p : (P \ S : Finset ℕ)) → Fin k) := by
        rw [Fintype.card_congr splitCol, Fintype.card_prod, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe, hSm.2]
      rw [hcard_good, hcard_all]
      ring
    -- Pointwise identity: `∑ S ∈ P.powersetCard k, Y S g = (k^k / k!) * avg_col (∑ c, Y (img c) g)`
    have hcolor_id : ∀ g : ∀ p, G p,
        ∑ S ∈ P.powersetCard k, Y S g =
          ((k : ℝ) ^ k / (k.factorial : ℝ)) *
            finAvg (fun col : (p : P) → Fin k ↦
              ∑ c ∈ Fintype.piFinset (colorBlock col), Y (Finset.univ.image c) g) := by
      intro g
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk_ne : ((k : ℝ) ^ k) ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hk_pos.ne')
      have hcard_ne : (Fintype.card ((p : P) → Fin k) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      -- For fixed `col`, `c ↦ Finset.univ.image c` is injective on `piFinset (colorBlock col)`
      have hcol_inj : ∀ col : (p : P) → Fin k,
          Set.InjOn (fun c : Fin k → ℕ ↦ Finset.univ.image c)
            (Fintype.piFinset (colorBlock col) : Set (Fin k → ℕ)) := by
        intro col c₁ hc₁ c₂ hc₂ hEq
        dsimp only at hEq
        simp only [Finset.mem_coe, Fintype.mem_piFinset] at hc₁ hc₂
        funext a
        have hmem : c₁ a ∈ Finset.univ.image c₂ :=
          hEq ▸ Finset.mem_image_of_mem c₁ (Finset.mem_univ a)
        obtain ⟨b, _, hba⟩ := Finset.mem_image.mp hmem
        have hab : b = a := by
          by_contra hne
          exact Finset.disjoint_left.mp (hblock_disj col b a hne) (hc₂ b) (hba.symm ▸ hc₁ a)
        exact (hab ▸ hba).symm
      have hcol_sub : ∀ col : (p : P) → Fin k,
          (Fintype.piFinset (colorBlock col)).image (fun c : Fin k → ℕ ↦ Finset.univ.image c) =
            (P.powersetCard k).filter (fun S ↦
              ∃ c ∈ Fintype.piFinset (colorBlock col), Finset.univ.image c = S) := by
        intro col
        ext S
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨c, hc, rfl⟩
          have hc_mem := Fintype.mem_piFinset.mp hc
          refine ⟨⟨fun p hp ↦ ?_, ?_⟩, c, hc, rfl⟩
          · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
            exact hblock_sub col a (hc_mem a)
          · have hcinj : Function.Injective c := fun a b hab ↦ by
              by_contra hne
              exact Finset.disjoint_left.mp (hblock_disj col a b hne)
                (hc_mem a) (hab.symm ▸ hc_mem b)
            rw [Finset.card_image_of_injective _ hcinj, Finset.card_univ, Fintype.card_fin]
        · rintro ⟨_, c, hc, rfl⟩
          exact ⟨c, hc, rfl⟩
      have hsum_col :
          ∑ col : (p : P) → Fin k,
            ∑ c ∈ Fintype.piFinset (colorBlock col), Y (Finset.univ.image c) g =
          ∑ S ∈ P.powersetCard k,
            (((Finset.univ : Finset ((p : P) → Fin k)).filter (fun col ↦
              ∃ c ∈ Fintype.piFinset (colorBlock col), Finset.univ.image c = S)).card : ℝ) *
              Y S g := by
        have hstep : ∀ col : (p : P) → Fin k,
            ∑ c ∈ Fintype.piFinset (colorBlock col), Y (Finset.univ.image c) g =
              ∑ S ∈ P.powersetCard k,
                if ∃ c ∈ Fintype.piFinset (colorBlock col), Finset.univ.image c = S
                then Y S g else 0 := fun col ↦ by
          rw [← Finset.sum_image (f := fun S ↦ Y S g) (hcol_inj col), hcol_sub col,
            Finset.sum_filter]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [finAvg_def, hsum_col]
      have hterm_eq : ∀ S ∈ P.powersetCard k,
          ((k : ℝ) ^ k / (k.factorial : ℝ)) * (Fintype.card ((p : P) → Fin k) : ℝ)⁻¹ *
            ((((Finset.univ : Finset ((p : P) → Fin k)).filter (fun col ↦
              ∃ c ∈ Fintype.piFinset (colorBlock col), Finset.univ.image c = S)).card : ℝ) *
              Y S g) = Y S g := by
        intro S hS
        have hc := congrArg (Nat.cast (R := ℝ)) (hcount_color S hS)
        push_cast at hc
        field_simp [hfac_ne, hcard_ne]
        congr 1
        rw [mul_comm, hc]
      rw [← mul_assoc, Finset.mul_sum]
      exact (Finset.sum_congr rfl hterm_eq).symm
    -- Apply Jensen `finAvg_pow_le` to the coloring average, swap with `finAvgOn P`, and apply
    -- `multilinear_ustat_pow_le` to each coloring `col`!
    have hpt_r : ∀ g : ∀ p, G p,
        (∑ S ∈ P.powersetCard k, Y S g) ^ r ≤
          ((k : ℝ) ^ k / (k.factorial : ℝ)) ^ r *
            finAvg (fun col : (p : P) → Fin k ↦
              (∑ c ∈ Fintype.piFinset (colorBlock col), Y (Finset.univ.image c) g) ^ r) := by
      intro g
      rw [hcolor_id g, mul_pow]
      refine mul_le_mul_of_nonneg_left (finAvg_pow_le (fun col ↦
        Finset.sum_nonneg fun c _ ↦ hY _ _) r) (by positivity)
    refine (finAvgOn_mono P base hpt_r).trans ?_
    rw [finAvgOn_mul_const]
    have hswap :
        finAvgOn P base (fun g ↦ finAvg (fun col : (p : P) → Fin k ↦
          (∑ c ∈ Fintype.piFinset (colorBlock col), Y (Finset.univ.image c) g) ^ r)) =
        finAvg (fun col : (p : P) → Fin k ↦ finAvgOn P base (fun g ↦
          (∑ c ∈ Fintype.piFinset (colorBlock col), Y (Finset.univ.image c) g) ^ r)) := by
      simp only [finAvgOn, finAvg_def]
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      ring
    rw [hswap]
    have hcol_le : ∀ col : (p : P) → Fin k,
        finAvgOn P base (fun g ↦
          (∑ c ∈ Fintype.piFinset (colorBlock col), Y (Finset.univ.image c) g) ^ r) ≤
        (rosenthalConst r : ℝ) ^ k *
          ∑ j ∈ Finset.range (k + 1),
            ∑ A ∈ P.powersetCard j,
              finAvgOn A base (fun g ↦
                (∑ B ∈ (P \ A).powersetCard (k - j), finAvgOn B g (Y (A ∪ B))) ^ r) := fun col ↦
      multilinear_ustat_pow_le hr k P (colorBlock col) (hblock_sub col) (hblock_disj col)
        Y hY hY_dep base
    calc ((k : ℝ) ^ k / (k.factorial : ℝ)) ^ r *
            finAvg (fun col : (p : P) → Fin k ↦ finAvgOn P base (fun g ↦
              (∑ c ∈ Fintype.piFinset (colorBlock col), Y (Finset.univ.image c) g) ^ r))
        ≤ ((k : ℝ) ^ k / (k.factorial : ℝ)) ^ r *
            finAvg (fun _ : (p : P) → Fin k ↦
              (rosenthalConst r : ℝ) ^ k *
                ∑ j ∈ Finset.range (k + 1),
                  ∑ A ∈ P.powersetCard j,
                    finAvgOn A base (fun g ↦
                      (∑ B ∈ (P \ A).powersetCard (k - j), finAvgOn B g (Y (A ∪ B))) ^ r)) :=
          mul_le_mul_of_nonneg_left (finAvg_mono hcol_le) (by positivity)
      _ = (((k : ℝ) ^ k / (k.factorial : ℝ)) ^ r * (rosenthalConst r : ℝ) ^ k) *
            ∑ j ∈ Finset.range (k + 1),
              ∑ A ∈ P.powersetCard j,
                finAvgOn A base (fun g ↦
                  (∑ B ∈ (P \ A).powersetCard (k - j), finAvgOn B g (Y (A ∪ B))) ^ r) := by
          rw [finAvg_const, mul_assoc]


end MeasureTheory.IonescuWainger
