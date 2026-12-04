module

public import PaperLib.Probability.RandomMatrixUniversality.DeterminantalCorrelation
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Determinantal Gap Convergence and Uniform Boundary Anti-Concentration

Under standard Lean axioms, finite inclusion--exclusion series, dominated convergence of joint
`k`-point upper-edge
gap probabilities, and uniform 1-point boundary anti-concentration for determinantal ensembles.

## Main declarations

* `upperCount`, `detGapEvent`, `detGapProb`, `gapBlockIndex`.
* Exact finite inclusion--exclusion: `indicator_eq_nat_sum_choose`,
  `integral_indicator_occ_eq_tsum`.
* Order-statistic equivalence, DCT gap convergence, and uniform boundary anti-concentration:
  `antitone_le_iff_upperCount_le`, `tendsto_detGapProb_of_kernel_tendsto`,
  `detGapProb_sub_le_sum_integral_diag`.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace ProbabilityTheory

/-! ### Upper-tail counts, gap events, and block indices -/

/-- Number of coordinates of `x : Fin N → ℝ` strictly exceeding `t`. -/
def upperCount {N : ℕ} (x : Fin N → ℝ) (t : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin N ↦ t < x i).card

/-- Symmetric event corresponding to the ordered top-`k` coordinates satisfying `x_{(r)} ≤ s_r`. -/
def detGapEvent {N k : ℕ} (s : Fin k → ℝ) : Set (Fin N → ℝ) :=
  {x | ∀ r : Fin k, upperCount x (s r) ≤ r.val}

/-- Joint `k`-point upper-edge gap probability under `detDensity φ`. -/
def detGapProb {N k : ℕ} (φ : Fin N → ℝ → ℝ) (s : Fin k → ℝ) : ℝ :=
  ∫ x : Fin N → ℝ, (detGapEvent s).indicator (detDensity φ) x

/-- Block index map `Fin (∑ j, d j) → Fin p` assigning the first `d 0` coordinates to `0`, etc. -/
def gapBlockIndex {p : ℕ} (d : Fin p → ℕ) : Fin (∑ j : Fin p, d j) → Fin p :=
  fun a ↦ (finSigmaFinEquiv.symm a).1

@[simp]
theorem upperCount_comp_perm {N : ℕ} (x : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (t : ℝ) :
    upperCount (x ∘ σ) t = upperCount x t := by
  unfold upperCount
  refine Finset.card_bij (fun i _ ↦ σ i)
    (fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact hi)
    (fun _ _ _ _ h ↦ σ.injective h)
    (fun j hj ↦ ⟨σ.symm j, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Equiv.apply_symm_apply] at hj ⊢
      exact hj, σ.apply_symm_apply j⟩)

/-- Exact finite inclusion--exclusion identity for binomial coefficients:
for `n ≤ M`, `1_{n = m} = ∑_{d = m}^{M} (-1)^{d - m} C(d, m) C(n, d)`. -/
theorem indicator_eq_nat_sum_choose (m n M : ℕ) (hM : n ≤ M) :
    (if n = m then (1 : ℝ) else 0) =
      ∑ d ∈ Finset.Icc m M, (-1 : ℝ) ^ (d - m) * (d.choose m : ℝ) * (n.choose d : ℝ) := by
  by_cases hmn : m ≤ n
  · have hsub : Finset.Icc m n ⊆ Finset.Icc m M := Finset.Icc_subset_Icc_right hM
    rw [← Finset.sum_subset hsub]
    · have hrew : ∑ d ∈ Finset.Icc m n, (-1 : ℝ) ^ (d - m) * (d.choose m : ℝ) * (n.choose d : ℝ) =
          (n.choose m : ℝ) * ∑ k ∈ Finset.range (n - m + 1),
            (-1 : ℝ) ^ k * ((n - m).choose k : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun d _ ↦ d - m)
          (fun d hd ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega))
          (fun d₁ hd₁ d₂ hd₂ h ↦ by
            have h1 := (Finset.mem_Icc.mp hd₁).1
            have h2 := (Finset.mem_Icc.mp hd₂).1; omega)
          (fun k hk ↦ ⟨m + k, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hk; omega),
            Nat.add_sub_cancel_left m k⟩)
          (fun d hd ↦ by
            have h1 := (Finset.mem_Icc.mp hd).1
            have h2 := (Finset.mem_Icc.mp hd).2
            have hnat : n.choose d * d.choose m = n.choose m * (n - m).choose (d - m) :=
              Nat.choose_mul h1
            have hcast : (d.choose m : ℝ) * (n.choose d : ℝ) =
                (n.choose m : ℝ) * ((n - m).choose (d - m) : ℝ) := by
              rw [mul_comm]; exact_mod_cast hnat
            calc (-1 : ℝ) ^ (d - m) * (d.choose m : ℝ) * (n.choose d : ℝ)
                = (-1 : ℝ) ^ (d - m) * ((d.choose m : ℝ) * (n.choose d : ℝ)) := by ring
              _ = (-1 : ℝ) ^ (d - m) * ((n.choose m : ℝ) * ((n - m).choose (d - m) : ℝ)) := by
                  rw [hcast]
              _ = (n.choose m : ℝ) * ((-1 : ℝ) ^ (d - m) * ((n - m).choose (d - m) : ℝ)) := by
                  ring)
      rw [hrew]
      by_cases heq : n = m
      · subst heq; simp
      · have hpos : n - m ≠ 0 := by omega
        have hzero : ∑ k ∈ Finset.range (n - m + 1), (-1 : ℝ) ^ k * ((n - m).choose k : ℝ) = 0 := by
          have h := add_pow (-1 : ℝ) (1 : ℝ) (n - m)
          simp only [neg_add_cancel, zero_pow hpos, one_pow, mul_one] at h
          exact h.symm
        simp [heq, hzero]
    · intro d hd hnot
      have h1 := (Finset.mem_Icc.mp hd).1
      have hgt : n < d := by
        by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨h1, not_lt.mp hle⟩)
      simp [Nat.choose_eq_zero_of_lt hgt]
  · have hne : n ≠ m := by omega
    rw [ite_eq_right hne]
    symm
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hgt : n < d := by have := (Finset.mem_Icc.mp hd).1; omega
    simp [Nat.choose_eq_zero_of_lt hgt]

private lemma prod_descFactorial_card_filter_eq_sum_emb {N p : ℕ} {I : Fin p → Set ℝ}
    [∀ j, DecidablePred (· ∈ I j)]
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂))
    (d : Fin p → ℕ) (x : Fin N → ℝ) :
    ∏ j : Fin p, (((Finset.univ.filter fun i : Fin N ↦ x i ∈ I j).card.descFactorial (d j) : ℕ) :
        ℝ) =
      ∑ ι : Fin (∑ j : Fin p, d j) ↪ Fin N,
        ∏ a : Fin (∑ j : Fin p, d j), (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a)) := by
  classical
  let S : Fin p → Finset (Fin N) := fun j ↦ Finset.univ.filter fun i : Fin N ↦ x i ∈ I j
  have hSdisj : ∀ j₁ j₂ : Fin p, j₁ ≠ j₂ → Disjoint (S j₁) (S j₂) := fun j₁ j₂ hne ↦ by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact Set.disjoint_left.mp (hdisj hne)
      (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  have hRHS_card : ∑ ι : Fin (∑ j : Fin p, d j) ↪ Fin N,
      ∏ a : Fin (∑ j : Fin p, d j), (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a)) =
      ((Finset.univ.filter fun ι : Fin (∑ j : Fin p, d j) ↪ Fin N ↦
        ∀ a, x (ι a) ∈ I (gapBlockIndex d a)).card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun ι : Fin (∑ j : Fin p, d j) ↪ Fin N ↦ ∀ a, x (ι a) ∈ I (gapBlockIndex d a))]
    have h1 : ∑ ι ∈ Finset.univ.filter
        (fun ι : Fin (∑ j : Fin p, d j) ↪ Fin N ↦ ∀ a, x (ι a) ∈ I (gapBlockIndex d a)),
        ∏ a : Fin (∑ j : Fin p, d j), (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a)) =
        ((Finset.univ.filter fun ι : Fin (∑ j : Fin p, d j) ↪ Fin N ↦
          ∀ a, x (ι a) ∈ I (gapBlockIndex d a)).card : ℝ) := by
      rw [Finset.sum_congr rfl fun ι hι ↦ Finset.prod_eq_one fun a _ ↦ by
        simp [Set.indicator_of_mem ((Finset.mem_filter.mp hι).2 a)],
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have h0 : ∑ ι ∈ Finset.univ.filter
        (fun ι : Fin (∑ j : Fin p, d j) ↪ Fin N ↦ ¬ ∀ a, x (ι a) ∈ I (gapBlockIndex d a)),
        ∏ a : Fin (∑ j : Fin p, d j),
          (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a)) = 0 := by
      refine Finset.sum_eq_zero fun ι hι ↦ ?_
      have hnot := (Finset.mem_filter.mp hι).2; push Not at hnot
      obtain ⟨a, ha⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ a) (Set.indicator_of_notMem ha _)
    rw [h1, h0, add_zero]
  rw [hRHS_card]
  norm_cast
  have hLHS_card : ∏ j : Fin p, (S j).card.descFactorial (d j) =
      Fintype.card (∀ j : Fin p, Fin (d j) ↪ {i : Fin N // i ∈ S j}) := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  rw [hLHS_card]
  symm
  refine Finset.card_bij
    (fun ι hι j ↦
      { toFun := fun b ↦ ⟨ι (finSigmaFinEquiv ⟨j, b⟩), by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
          simpa [gapBlockIndex] using (Finset.mem_filter.mp hι).2 (finSigmaFinEquiv ⟨j, b⟩)⟩
        inj' := fun b₁ b₂ hb ↦ by
          have h2 := finSigmaFinEquiv.injective (ι.injective (congrArg Subtype.val hb))
          exact eq_of_heq (Sigma.mk.inj h2).2 })
    (fun _ _ ↦ Finset.mem_univ _)
    (fun ι₁ _ ι₂ _ hEq ↦ Function.Embedding.ext fun a ↦ by
      let s := finSigmaFinEquiv.symm a
      have ha : finSigmaFinEquiv s = a := finSigmaFinEquiv.apply_symm_apply a
      have h := congrArg (fun f : ∀ j : Fin p, Fin (d j) ↪ {i : Fin N // i ∈ S j} ↦
        (f s.1 s.2).1) hEq
      change ι₁ (finSigmaFinEquiv s) = ι₂ (finSigmaFinEquiv s) at h
      rwa [ha] at h)
    (fun f _ ↦ by
      let ι : Fin (∑ j : Fin p, d j) ↪ Fin N :=
        { toFun := fun a ↦ (f (finSigmaFinEquiv.symm a).1 (finSigmaFinEquiv.symm a).2).1
          inj' := fun a₁ a₂ h ↦ by
            set s₁ := finSigmaFinEquiv.symm a₁
            set s₂ := finSigmaFinEquiv.symm a₂
            change (f s₁.1 s₁.2).1 = (f s₂.1 s₂.2).1 at h
            have hj : s₁.1 = s₂.1 := by
              by_contra hne
              exact Finset.disjoint_left.mp (hSdisj s₁.1 s₂.1 hne)
                (f s₁.1 s₁.2).2 (h ▸ (f s₂.1 s₂.2).2)
            have hs : s₁ = s₂ := by
              rcases s₁ with ⟨j₁, b₁⟩
              rcases s₂ with ⟨j₂, b₂⟩
              dsimp only at hj h; subst hj
              have hb : b₁ = b₂ := (f j₁).injective (Subtype.ext h)
              subst hb; rfl
            exact finSigmaFinEquiv.symm.injective hs }
      refine ⟨ι, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ↦
        (Finset.mem_filter.mp (f _ _).2).2⟩, funext fun j ↦ Function.Embedding.ext fun b ↦
          Subtype.ext ?_⟩
      change (f (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, b⟩)).1
        (finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, b⟩)).2).1 = (f j b).1
      rw [Equiv.symm_apply_apply])

/-- Exact finite inclusion--exclusion series for the joint occupation probability of pairwise
disjoint measurable sets `I : Fin p → Set ℝ` under `detDensity φ`. -/
theorem integral_indicator_occ_eq_tsum {N p : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    {I : Fin p → Set ℝ} [∀ j, DecidablePred (· ∈ I j)]
    (hIm : ∀ j, MeasurableSet (I j))
    (hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂))
    (m : Fin p → ℕ) :
    ∫ x : Fin N → ℝ,
        ({x : Fin N → ℝ | ∀ j : Fin p,
          (Finset.univ.filter fun i : Fin N ↦ x i ∈ I j).card = m j}).indicator
          (detDensity φ) x =
      ∑' d : Fin p → ℕ,
        if ∀ j, m j ≤ d j then
          (∏ j : Fin p, (-1 : ℝ) ^ (d j - m j) /
            (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
          ∫ y : Fin (∑ j : Fin p, d j) → ℝ,
            (∏ a : Fin (∑ j : Fin p, d j),
              (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (y a)) *
            (gramKernelMatrix (gramKernel φ) y).det
        else 0 := by
  let term : (Fin p → ℕ) → ℝ := fun d ↦
    if ∀ j, m j ≤ d j then
      (∏ j : Fin p, (-1 : ℝ) ^ (d j - m j) /
        (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
      ∫ y : Fin (∑ j : Fin p, d j) → ℝ,
        (∏ a : Fin (∑ j : Fin p, d j),
          (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (y a)) *
        (gramKernelMatrix (gramKernel φ) y).det
    else 0
  let B : Finset (Fin p → ℕ) := Fintype.piFinset fun j : Fin p ↦ Finset.Icc (m j) N
  have hsupp : ∀ d : Fin p → ℕ, d ∉ B → term d = 0 := by
    intro d hd
    dsimp only [term]
    by_cases hmd : ∀ j, m j ≤ d j
    · rw [ite_eq_left hmd]
      have hgt : ∃ j : Fin p, N < d j := by
        by_contra hall; push Not at hall
        exact hd (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_Icc.mpr ⟨hmd j, hall j⟩)
      obtain ⟨j₀, hj₀⟩ := hgt
      have hsum_gt : N < ∑ j : Fin p, d j :=
        lt_of_lt_of_le hj₀ (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (d j)) (Finset.mem_univ j₀))
      simp [det_gramKernelMatrix_eq_zero_of_lt hsum_gt]
    · exact ite_eq_right hmd
  rw [tsum_eq_sum hsupp]
  have hpw : ∀ x : Fin N → ℝ,
      ({x : Fin N → ℝ | ∀ j : Fin p,
        (Finset.univ.filter fun i : Fin N ↦ x i ∈ I j).card = m j}).indicator
        (detDensity φ) x =
      ∑ d ∈ B,
        (∏ j : Fin p, (-1 : ℝ) ^ (d j - m j) /
          (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
        ((∑ ι : Fin (∑ j : Fin p, d j) ↪ Fin N,
          ∏ a : Fin (∑ j : Fin p, d j),
            (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a))) * detDensity φ x) := by
    intro x
    let N_occ : Fin p → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin N ↦ x i ∈ I j).card
    have hind : ({x : Fin N → ℝ | ∀ j : Fin p,
        (Finset.univ.filter fun i : Fin N ↦ x i ∈ I j).card = m j}).indicator
        (detDensity φ) x = (∏ j : Fin p, if N_occ j = m j then (1 : ℝ) else 0) *
        detDensity φ x := by
      by_cases hx : ∀ j : Fin p, N_occ j = m j
      · rw [Set.indicator_of_mem hx, Finset.prod_eq_one fun j _ ↦ ite_eq_left (hx j), one_mul]
      · rw [Set.indicator_of_notMem hx]
        push Not at hx; obtain ⟨j, hj⟩ := hx
        rw [Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj), zero_mul]
    rw [hind]
    have hprod_sum : ∏ j : Fin p, (if N_occ j = m j then (1 : ℝ) else 0) =
        ∑ d ∈ B, ∏ j : Fin p,
          (-1 : ℝ) ^ (d j - m j) * ((d j).choose (m j) : ℝ) * ((N_occ j).choose (d j) : ℝ) := by
      have h1 : ∀ j : Fin p, (if N_occ j = m j then (1 : ℝ) else 0) =
          ∑ d ∈ Finset.Icc (m j) N,
            (-1 : ℝ) ^ (d - m j) * (d.choose (m j) : ℝ) * ((N_occ j).choose d : ℝ) := fun j ↦
        indicator_eq_nat_sum_choose (m j) (N_occ j) N
          ((Finset.card_le_univ _).trans_eq (Fintype.card_fin N))
      simp_rw [h1]
      exact Finset.prod_univ_sum (t := fun j ↦ Finset.Icc (m j) N)
        (f := fun j d ↦ (-1 : ℝ) ^ (d - m j) * (d.choose (m j) : ℝ) * ((N_occ j).choose d : ℝ))
    rw [hprod_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hmd : ∀ j, m j ≤ d j := fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd j)).1
    have hfact : ∀ j : Fin p,
        (-1 : ℝ) ^ (d j - m j) * ((d j).choose (m j) : ℝ) * ((N_occ j).choose (d j) : ℝ) =
        ((-1 : ℝ) ^ (d j - m j) / (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
          ((N_occ j).descFactorial (d j) : ℝ) := fun j ↦ by
      have hch1 : ((d j).choose (m j) : ℝ) * (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ) =
          ((d j).factorial : ℝ) := by
        have hnat := Nat.choose_mul_factorial_mul_factorial (hmd j)
        rw [mul_assoc] at hnat
        exact_mod_cast hnat
      have hch2 : ((N_occ j).choose (d j) : ℝ) * ((d j).factorial : ℝ) =
          ((N_occ j).descFactorial (d j) : ℝ) := by
        rw [mul_comm]
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (N_occ j) (d j)).symm
      have hne1 : (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
      have hne2 : ((d j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_div_of_mul_eq hne1 hch1, eq_div_of_mul_eq hne2 hch2]
      field_simp [hne1, hne2]
    simp_rw [hfact, Finset.prod_mul_distrib]
    rw [prod_descFactorial_card_filter_eq_sum_emb hdisj d x, mul_assoc]
  rw [show (fun x ↦ ({x : Fin N → ℝ | ∀ j : Fin p,
      (Finset.univ.filter fun i : Fin N ↦ x i ∈ I j).card = m j}).indicator (detDensity φ) x) =
      fun x ↦ ∑ d ∈ B, (∏ j : Fin p, (-1 : ℝ) ^ (d j - m j) /
        (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
        ((∑ ι : Fin (∑ j : Fin p, d j) ↪ Fin N,
          ∏ a : Fin (∑ j : Fin p, d j),
            (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a))) * detDensity φ x) from
    funext hpw]
  have hint_d : ∀ d ∈ B, Integrable (fun x : Fin N → ℝ ↦
      (∏ j : Fin p, (-1 : ℝ) ^ (d j - m j) /
        (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
      ((∑ ι : Fin (∑ j : Fin p, d j) ↪ Fin N,
        ∏ a : Fin (∑ j : Fin p, d j),
          (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a))) * detDensity φ x)) volume := by
    intro d _
    refine Integrable.const_mul ?_ _
    have hmeas : Measurable (fun x : Fin N → ℝ ↦ ∑ ι : Fin (∑ j : Fin p, d j) ↪ Fin N,
        ∏ a : Fin (∑ j : Fin p, d j),
          (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a))) :=
      Finset.measurable_sum _ fun ι _ ↦ Finset.measurable_prod _ fun a _ ↦
        (measurable_const.indicator (hIm (gapBlockIndex d a))).comp (measurable_pi_apply (ι a))
    exact Integrable.bdd_mul (integrable_detDensity hL2) hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        calc |∑ ι : Fin (∑ j : Fin p, d j) ↪ Fin N,
                ∏ a : Fin (∑ j : Fin p, d j),
                  (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a))|
            ≤ ∑ ι : Fin (∑ j : Fin p, d j) ↪ Fin N,
                |∏ a : Fin (∑ j : Fin p, d j),
                  (I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ι : Fin (∑ j : Fin p, d j) ↪ Fin N, (1 : ℝ) :=
              Finset.sum_le_sum fun ι _ ↦ by
                rw [Finset.abs_prod]
                calc ∏ a : Fin (∑ j : Fin p, d j),
                        |(I (gapBlockIndex d a)).indicator (1 : ℝ → ℝ) (x (ι a))|
                    ≤ ∏ _a : Fin (∑ j : Fin p, d j), (1 : ℝ) :=
                      Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun a _ ↦ by
                        by_cases hmem : x (ι a) ∈ I (gapBlockIndex d a) <;> simp [hmem]
                  _ = 1 := Finset.prod_const_one
          _ = (Fintype.card (Fin (∑ j : Fin p, d j) ↪ Fin N) : ℝ) := by simp)
  rw [integral_finsetSum B hint_d]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hmd : ∀ j, m j ≤ d j := fun j ↦ (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hd j)).1
  dsimp only [term]
  rw [ite_eq_left hmd, integral_const_mul]
  congr 1
  exact integral_sum_emb_mul_detDensity hL2 hortho
    (fun a ↦ measurable_const.indicator (hIm (gapBlockIndex d a)))
    (fun a ↦ ⟨1, fun u ↦ by by_cases h : u ∈ I (gapBlockIndex d a) <;> simp [h]⟩)

/-! ### Order-statistic equivalence, DCT gap convergence, and boundary anti-concentration -/

/-- For an antitone vector `x : Fin N → ℝ`, `x r ≤ t ↔ upperCount x t ≤ r.val`. -/
theorem antitone_le_iff_upperCount_le {N : ℕ} {x : Fin N → ℝ} (hx : Antitone x)
    (r : Fin N) (t : ℝ) : x r ≤ t ↔ upperCount x t ≤ r.val := by
  unfold upperCount
  constructor
  · intro hle
    have hsub : (Finset.univ.filter fun i : Fin N ↦ t < x i) ⊆
        Finset.univ.filter fun i : Fin N ↦ i.val < r.val := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      by_contra hge
      linarith [hx (not_lt.mp hge)]
    calc (Finset.univ.filter fun i : Fin N ↦ t < x i).card
        ≤ (Finset.univ.filter fun i : Fin N ↦ i.val < r.val).card := Finset.card_le_card hsub
      _ = r.val := by
          have hbij : (Finset.univ.filter fun i : Fin N ↦ i.val < r.val).card =
              (Finset.range r.val).card :=
            Finset.card_bij (fun i _ ↦ i.val)
              (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) r.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
          rw [hbij, Finset.card_range]
  · intro hcard
    by_contra hgt; push Not at hgt
    have hsub : (Finset.univ.filter fun i : Fin N ↦ i.val ≤ r.val) ⊆
        Finset.univ.filter fun i : Fin N ↦ t < x i := fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact lt_of_lt_of_le hgt (hx hi)
    have hle_card : r.val + 1 ≤ (Finset.univ.filter fun i : Fin N ↦ t < x i).card := by
      calc r.val + 1 = (Finset.range (r.val + 1)).card := (Finset.card_range _).symm
        _ = (Finset.univ.filter fun i : Fin N ↦ i.val ≤ r.val).card := by
            symm
            refine Finset.card_bij (fun i _ ↦ i.val)
              (fun i hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2))
              (fun _ _ _ _ h ↦ Fin.ext h)
              (fun k hk ↦ ⟨⟨k, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) r.isLt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  Nat.le_of_lt_succ (Finset.mem_range.mp hk)⟩, rfl⟩)
        _ ≤ (Finset.univ.filter fun i : Fin N ↦ t < x i).card := Finset.card_le_card hsub
    omega

private lemma summable_pi_prod_of_nonneg {p : ℕ} (g : Fin p → ℕ → ℝ)
    (hg_nonneg : ∀ j n, 0 ≤ g j n) (hg_sum : ∀ j, Summable (g j)) :
    Summable fun d : Fin p → ℕ ↦ ∏ j : Fin p, g j (d j) := by
  refine summable_of_sum_le (c := ∏ j : Fin p, ∑' n : ℕ, g j n)
    (fun d : Fin p → ℕ ↦ Finset.prod_nonneg fun j _ ↦ hg_nonneg j (d j)) fun s ↦ ?_
  let t : Fin p → Finset ℕ := fun j ↦ s.image fun d ↦ d j
  have hsub : s ⊆ Fintype.piFinset t := fun d hd ↦
    Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_image_of_mem (fun d ↦ d j) hd
  calc ∑ d ∈ s, ∏ j : Fin p, g j (d j)
      ≤ ∑ d ∈ Fintype.piFinset t, ∏ j : Fin p, g j (d j) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦
          Finset.prod_nonneg fun j _ ↦ hg_nonneg j (d j)
    _ = ∏ j : Fin p, ∑ n ∈ t j, g j n := (Finset.prod_univ_sum (t := t) (f := g)).symm
    _ ≤ ∏ j : Fin p, ∑' n : ℕ, g j n :=
        Finset.prod_le_prod₀ (fun j _ ↦ Finset.sum_nonneg fun n _ ↦ hg_nonneg j n)
          fun j _ ↦ (hg_sum j).sum_le_tsum _ fun n _ ↦ hg_nonneg j n

private lemma summable_pi_inv_factorial_pow {p : ℕ} (m : Fin p → ℕ) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun d : Fin p → ℕ ↦
      if ∀ j, m j ≤ d j then
        ∏ j : Fin p, C ^ (d j) / (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)
      else 0 := by
  let g : Fin p → ℕ → ℝ := fun j n ↦
    if m j ≤ n then C ^ n / (((m j).factorial * (n - m j).factorial : ℕ) : ℝ) else 0
  have hg_nonneg : ∀ j n, 0 ≤ g j n := fun j n ↦ by dsimp only [g]; split_ifs <;> positivity
  have hg_sum : ∀ j : Fin p, Summable (g j) := fun j ↦ by
    have hexp : Summable fun k : ℕ ↦
        (C ^ (m j) / ((m j).factorial : ℝ)) * (C ^ k / (k.factorial : ℝ)) :=
      (Real.summable_pow_div_factorial C).mul_left _
    have hshift : Summable fun n : ℕ ↦ g j (n + m j) := by
      refine hexp.congr fun k ↦ ?_
      simp only [g, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_mul]
      rw [pow_add]; ring
    exact (summable_nat_add_iff (m j)).mp hshift
  have hprod_eq : ∀ d : Fin p → ℕ,
      (if ∀ j, m j ≤ d j then
        ∏ j : Fin p, C ^ (d j) / (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)
      else 0) = ∏ j : Fin p, g j (d j) := fun d ↦ by
    by_cases h : ∀ j, m j ≤ d j
    · simp [g, h]
    · rw [ite_eq_right h]
      push Not at h; obtain ⟨j, hj⟩ := h
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g, hj])).symm
  simp_rw [hprod_eq]
  exact summable_pi_prod_of_nonneg g hg_nonneg hg_sum

private lemma aestronglyMeasurable_det_gramKernel {N r : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume) :
    AEStronglyMeasurable (fun y : Fin r → ℝ ↦ (gramKernelMatrix (gramKernel φ) y).det) volume := by
  simp only [Matrix.det_apply, gramKernelMatrix_apply, gramKernel_apply, Units.smul_def,
    zsmul_eq_mul]
  refine Finset.aestronglyMeasurable_fun_sum
    (Finset.univ : Finset (Equiv.Perm (Fin r))) fun π _ ↦
    AEStronglyMeasurable.const_mul
      (Finset.aestronglyMeasurable_fun_prod (Finset.univ : Finset (Fin r))
        (f := fun b (y : Fin r → ℝ) ↦ ∑ j : Fin N, φ j (y (π b)) * φ j (y b)) fun b _ ↦
        Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin N))
          (f := fun j (y : Fin r → ℝ) ↦ φ j (y (π b)) * φ j (y b)) fun j _ ↦ ?_) _
  have hφj := (hL2 j).aestronglyMeasurable
  exact (hφj.comp_quasiMeasurePreserving
      (MeasureTheory.Measure.quasiMeasurePreserving_eval
        (fun _ : Fin r ↦ (volume : Measure ℝ)) (π b))).mul
    (hφj.comp_quasiMeasurePreserving
      (MeasureTheory.Measure.quasiMeasurePreserving_eval
        (fun _ : Fin r ↦ (volume : Measure ℝ)) b))

/-- **Abstract DCT convergence of determinantal joint `k`-point gap probabilities**:
if the kernels `K_n(u, v)` converge pointwise on `(a, ∞)²` to `K_lim(u, v)` and are uniformly
dominated on the diagonal by an `L¹((a, ∞))` function `g`, then `detGapProb (φ n) s` converges for
every `k ≥ 1` and every `s : Fin k → ℝ` with `∀ r, a < s r`. -/
theorem tendsto_detGapProb_of_kernel_tendsto
    {N : ℕ → ℕ} {φ : ∀ n, Fin (N n) → ℝ → ℝ}
    (hL2 : ∀ n j, MemLp (φ n j) 2 volume)
    (hortho : ∀ n j k, ∫ x, φ n j x * φ n k x = if j = k then 1 else 0)
    {K_lim : ℝ → ℝ → ℝ} {a : ℝ} {g : ℝ → ℝ}
    (hg_int : IntegrableOn g (Set.Ioi a) volume)
    (hdom : ∀ᶠ n in atTop, ∀ u, a < u → gramKernel (φ n) u u ≤ g u)
    (hconv : ∀ u v, a < u → a < v →
      Tendsto (fun n ↦ gramKernel (φ n) u v) atTop (𝓝 (K_lim u v)))
    {k : ℕ} (hk : 1 ≤ k) (s : Fin k → ℝ) (hs : ∀ r : Fin k, a < s r) :
    ∃ L : ℝ, Tendsto (fun n ↦ detGapProb (φ n) s) atTop (𝓝 L) := by
  classical
  let S : Finset ℝ := Finset.univ.image s
  have hS_ne : S.Nonempty := ⟨s ⟨0, hk⟩, Finset.mem_image_of_mem s (Finset.mem_univ _)⟩
  let p : ℕ := S.card
  have hp : 0 < p := Finset.card_pos.mpr hS_ne
  let t : Fin p ↪o ℝ := S.orderEmbOfFin rfl
  have ht_gt : ∀ j : Fin p, a < t j := fun j ↦ by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl j)
    exact hr ▸ hs r
  let I : Fin p → Set ℝ := fun j ↦
    if h : j.val + 1 < p then Set.Ioc (t j) (t ⟨j.val + 1, h⟩) else Set.Ioi (t j)
  have hIm : ∀ j : Fin p, MeasurableSet (I j) := fun j ↦ by
    dsimp only [I]; split_ifs <;> measurability
  have hI_sub : ∀ j : Fin p, I j ⊆ Set.Ioi a := fun j u hu ↦ by
    dsimp only [I] at hu; split_ifs at hu with h <;> exact lt_trans (ht_gt j) (by
      first | exact hu.1 | exact hu)
  have hdisj : Pairwise fun j₁ j₂ ↦ Disjoint (I j₁) (I j₂) := by
    intro j₁ j₂ hne
    wlog hlt : j₁ < j₂ generalizing j₁ j₂
    · exact (this hne.symm (lt_of_le_of_ne (not_lt.mp hlt) hne.symm)).symm
    have h1 : j₁.val + 1 < p := lt_of_le_of_lt hlt j₂.isLt
    rw [Set.disjoint_left]
    intro u hu₁ hu₂
    dsimp only [I] at hu₁ hu₂
    rw [dite_eq_left h1] at hu₁
    have hle : t ⟨j₁.val + 1, h1⟩ ≤ t j₂ :=
      t.monotone (show (⟨j₁.val + 1, h1⟩ : Fin p) ≤ j₂ from hlt)
    have hgt : t j₂ < u := by split_ifs at hu₂ <;> [exact hu₂.1; exact hu₂]
    linarith [hu₁.2]
  have hIoi_eq : ∀ l : Fin p, Set.Ioi (t l) =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin p ↦ l ≤ j), I j := by
    intro l; ext u
    simp only [Set.mem_Ioi, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hu
      let A := Finset.univ.filter fun j : Fin p ↦ t j < u
      have hA : A.Nonempty := ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
      let j := A.max' hA
      have htu : t j < u := (Finset.mem_filter.mp (Finset.max'_mem A hA)).2
      refine ⟨j, Finset.le_max' A l (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩), ?_⟩
      dsimp only [I]
      split_ifs with h
      · refine ⟨htu, ?_⟩
        by_contra hgt; push Not at hgt
        have hle := Finset.le_max' A ⟨j.val + 1, h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
        exact not_lt_of_ge hle (Nat.lt_succ_self j.val)
      · exact htu
    · rintro ⟨j, hlj, huj⟩
      have htu : t j < u := by dsimp only [I] at huj; split_ifs at huj <;> [exact huj.1; exact huj]
      exact lt_of_le_of_lt (t.monotone hlj) htu
  let idx : Fin k → Fin p := fun r ↦
    (S.orderIsoOfFin rfl).symm ⟨s r, Finset.mem_image_of_mem s (Finset.mem_univ r)⟩
  have hidx : ∀ r : Fin k, t (idx r) = s r := fun r ↦
    congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply
      ⟨s r, Finset.mem_image_of_mem s (Finset.mem_univ r)⟩)
  have hcount : ∀ (M : ℕ) (x : Fin M → ℝ) (r : Fin k),
      upperCount x (s r) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ idx r ≤ j),
          (Finset.univ.filter fun i : Fin M ↦ x i ∈ I j).card := by
    intro M x r
    unfold upperCount
    have hset : (Finset.univ.filter fun i : Fin M ↦ s r < x i) =
        (Finset.univ.filter fun j : Fin p ↦ idx r ≤ j).biUnion
          (fun j ↦ Finset.univ.filter fun i : Fin M ↦ x i ∈ I j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      rw [← hidx r]
      have h := Set.ext_iff.mp (hIoi_eq (idx r)) (x i)
      simpa only [Set.mem_Ioi, Set.mem_iUnion, exists_prop, Finset.mem_filter, Finset.mem_univ,
        true_and] using h
    rw [hset, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    exact Set.disjoint_left.mp (hdisj hne)
      (Finset.mem_filter.mp hi₁).2 (Finset.mem_filter.mp hi₂).2
  let validOcc : Finset (Fin p → ℕ) :=
    (Fintype.piFinset fun _ : Fin p ↦ Finset.range k).filter
      (fun m ↦ ∀ r : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin p ↦ idx r ≤ j), m j ≤ r.val)
  obtain ⟨r₀, _, hr₀⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem S rfl ⟨0, hp⟩)
  have hidx_r₀ : idx r₀ = ⟨0, hp⟩ := t.injective (by rw [hidx r₀, hr₀])
  have hevent_eq : ∀ (M : ℕ) (x : Fin M → ℝ),
      x ∈ detGapEvent s ↔
        (fun j : Fin p ↦ (Finset.univ.filter fun i : Fin M ↦ x i ∈ I j).card) ∈ validOcc := by
    intro M x
    simp only [detGapEvent, Set.mem_ofPred_eq, validOcc, Finset.mem_filter, Fintype.mem_piFinset,
      Finset.mem_range, hcount M x]
    refine ⟨fun h ↦ ⟨fun j ↦ ?_, h⟩, fun h ↦ h.2⟩
    have h0 := h r₀
    rw [hidx_r₀] at h0
    have hfilt : (Finset.univ.filter fun j : Fin p ↦ (⟨0, hp⟩ : Fin p) ≤ j) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ ↦ Nat.zero_le _
    rw [hfilt] at h0
    have hle := Finset.single_le_sum (f := fun j : Fin p ↦
      (Finset.univ.filter fun i : Fin M ↦ x i ∈ I j).card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    exact lt_of_le_of_lt (hle.trans h0) r₀.isLt
  have hgap_sum : ∀ n : ℕ, detGapProb (φ n) s =
      ∑ m ∈ validOcc, ∫ x : Fin (N n) → ℝ,
        ({x : Fin (N n) → ℝ | ∀ j : Fin p,
          (Finset.univ.filter fun i : Fin (N n) ↦ x i ∈ I j).card = m j}).indicator
          (detDensity (φ n)) x := by
    intro n
    unfold detGapProb
    have hpw : ∀ x : Fin (N n) → ℝ,
        (detGapEvent s).indicator (detDensity (φ n)) x =
        ∑ m ∈ validOcc,
          ({x : Fin (N n) → ℝ | ∀ j : Fin p,
            (Finset.univ.filter fun i : Fin (N n) ↦ x i ∈ I j).card = m j}).indicator
            (detDensity (φ n)) x := by
      intro x
      let occ : Fin p → ℕ := fun j ↦ (Finset.univ.filter fun i : Fin (N n) ↦ x i ∈ I j).card
      by_cases hx : x ∈ detGapEvent s
      · have hocc : occ ∈ validOcc := (hevent_eq (N n) x).mp hx
        rw [Set.indicator_of_mem hx, Finset.sum_eq_single occ]
        · exact (Set.indicator_of_mem (show x ∈ {x : Fin (N n) → ℝ | ∀ j : Fin p,
            (Finset.univ.filter fun i : Fin (N n) ↦ x i ∈ I j).card = occ j} from fun _ ↦ rfl)
            (detDensity (φ n))).symm
        · intro m _ hne; exact Set.indicator_of_notMem (fun h ↦ hne (funext h).symm) _
        · intro h; exact absurd hocc h
      · rw [Set.indicator_of_notMem hx]
        symm
        refine Finset.sum_eq_zero fun m hm ↦ Set.indicator_of_notMem (fun h ↦ ?_) _
        exact hx ((hevent_eq (N n) x).mpr ((funext h) ▸ hm))
    rw [show (detGapEvent s).indicator (detDensity (φ n)) = fun x ↦
        ∑ m ∈ validOcc, ({x : Fin (N n) → ℝ | ∀ j : Fin p,
          (Finset.univ.filter fun i : Fin (N n) ↦ x i ∈ I j).card = m j}).indicator
          (detDensity (φ n)) x from funext hpw]
    refine integral_finsetSum validOcc fun m _ ↦ (integrable_detDensity (hL2 n)).indicator ?_
    have hset : {x : Fin (N n) → ℝ | ∀ j : Fin p,
        (Finset.univ.filter fun i : Fin (N n) ↦ x i ∈ I j).card = m j} =
        ⋂ j : Fin p, (fun x : Fin (N n) → ℝ ↦
          ∑ i : Fin (N n), (I j).indicator (1 : ℝ → ℝ) (x i)) ⁻¹' {(m j : ℝ)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
      refine forall_congr' fun j ↦ ?_
      have hsum : ∑ i : Fin (N n), (I j).indicator (1 : ℝ → ℝ) (x i) =
          ((Finset.univ.filter fun i : Fin (N n) ↦ x i ∈ I j).card : ℝ) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (N n) ↦ x i ∈ I j)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin (N n) ↦ x i ∈ I j),
            (I j).indicator (1 : ℝ → ℝ) (x i) =
            ((Finset.univ.filter fun i : Fin (N n) ↦ x i ∈ I j).card : ℝ) := by
          have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin (N n) ↦ x i ∈ I j),
              (I j).indicator (1 : ℝ → ℝ) (x i) = 1 := fun i hi ↦
            Set.indicator_of_mem (Finset.mem_filter.mp hi).2 _
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin (N n) ↦ x i ∉ I j),
            (I j).indicator (1 : ℝ → ℝ) (x i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hi).2 _
        rw [h1, h0, add_zero]
      rw [hsum, Nat.cast_inj]
    rw [hset]
    exact MeasurableSet.iInter fun j ↦ (Finset.measurable_sum _ fun i _ ↦
      (measurable_const.indicator (hIm j)).comp (measurable_pi_apply i)) (MeasurableSet.singleton _)
  have hg_nonneg : ∀ u, a < u → 0 ≤ g u := by
    obtain ⟨n₀, hn₀⟩ := hdom.exists
    exact fun u hu ↦ (gramKernel_diag_nonneg (φ n₀) u).trans (hn₀ u hu)
  have hg_pos_int : Integrable (fun u ↦ (Set.Ioi a).indicator g u) volume :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioi).mpr hg_int
  let C : ℝ := ∫ u, (Set.Ioi a).indicator g u
  have hC_nonneg : 0 ≤ C := integral_nonneg fun u ↦ by
    by_cases h : u ∈ Set.Ioi a
    · rw [Set.indicator_of_mem h]; exact hg_nonneg u h
    · simp [Set.indicator_of_notMem h]
  have hconv_m : ∀ m : Fin p → ℕ, ∃ L_m : ℝ,
      Tendsto (fun n ↦ ∫ x : Fin (N n) → ℝ,
        ({x : Fin (N n) → ℝ | ∀ j : Fin p,
          (Finset.univ.filter fun i : Fin (N n) ↦ x i ∈ I j).card = m j}).indicator
          (detDensity (φ n)) x) atTop (𝓝 L_m) := by
    intro m
    let f : ℕ → (Fin p → ℕ) → ℝ := fun n d ↦
      if ∀ j, m j ≤ d j then
        (∏ j : Fin p, (-1 : ℝ) ^ (d j - m j) /
          (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
        ∫ y : Fin (∑ j : Fin p, d j) → ℝ,
          (∏ b : Fin (∑ j : Fin p, d j),
            (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
          (gramKernelMatrix (gramKernel (φ n)) y).det
      else 0
    let f_lim : (Fin p → ℕ) → ℝ := fun d ↦
      if ∀ j, m j ≤ d j then
        (∏ j : Fin p, (-1 : ℝ) ^ (d j - m j) /
          (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
        ∫ y : Fin (∑ j : Fin p, d j) → ℝ,
          (∏ b : Fin (∑ j : Fin p, d j),
            (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
          (gramKernelMatrix K_lim y).det
      else 0
    let bound : (Fin p → ℕ) → ℝ := fun d ↦
      if ∀ j, m j ≤ d j then
        ∏ j : Fin p, C ^ (d j) / (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)
      else 0
    have hsum_bound : Summable bound := summable_pi_inv_factorial_pow m C hC_nonneg
    have hterm_conv : ∀ d : Fin p → ℕ, Tendsto (fun n ↦ f n d) atTop (𝓝 (f_lim d)) := by
      intro d
      dsimp only [f, f_lim]
      by_cases hmd : ∀ j, m j ≤ d j
      · simp_rw [ite_eq_left hmd]
        refine Tendsto.const_mul _ ?_
        let r := ∑ j : Fin p, d j
        let F : ℕ → (Fin r → ℝ) → ℝ := fun n y ↦
          (∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
          (gramKernelMatrix (gramKernel (φ n)) y).det
        let F_lim : (Fin r → ℝ) → ℝ := fun y ↦
          (∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
          (gramKernelMatrix K_lim y).det
        let B_dom : (Fin r → ℝ) → ℝ := fun y ↦ ∏ b : Fin r, (Set.Ioi a).indicator g (y b)
        have hB_int : Integrable B_dom volume := Integrable.fintype_prod_dep fun _ ↦ hg_pos_int
        have hF_meas : ∀ n, AEStronglyMeasurable (F n) volume := fun n ↦
          ((Finset.measurable_prod _ fun b _ ↦
            (measurable_const.indicator (hIm (gapBlockIndex d b))).comp
              (measurable_pi_apply b)).aestronglyMeasurable).mul
            (aestronglyMeasurable_det_gramKernel (hL2 n))
        have hF_bound : ∀ᶠ n in atTop, ∀ᵐ y : Fin r → ℝ, ‖F n y‖ ≤ B_dom y := by
          filter_upwards [hdom] with n hn
          refine Filter.Eventually.of_forall fun y ↦ ?_
          dsimp only [F, B_dom]
          by_cases hall : ∀ b : Fin r, y b ∈ I (gapBlockIndex d b)
          · have h1 : ∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b) = 1 :=
              Finset.prod_eq_one fun b _ ↦ Set.indicator_of_mem (hall b) _
            rw [h1, one_mul, Real.norm_eq_abs, abs_of_nonneg (det_gramKernelMatrix_nonneg (φ n) y)]
            exact (det_gramKernelMatrix_le_prod_diag (φ n) y).trans
              (Finset.prod_le_prod₀ (fun b _ ↦ gramKernel_diag_nonneg (φ n) (y b)) fun b _ ↦ by
                have hgt : a < y b := hI_sub (gapBlockIndex d b) (hall b)
                rw [Set.indicator_of_mem hgt]; exact hn (y b) hgt)
          · push Not at hall; obtain ⟨b₀, hb₀⟩ := hall
            have h0 : ∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ b₀) (Set.indicator_of_notMem hb₀ _)
            rw [h0, zero_mul, norm_zero]
            exact Finset.prod_nonneg fun b _ ↦ by
              by_cases hgt : y b ∈ Set.Ioi a
              · rw [Set.indicator_of_mem hgt]; exact hg_nonneg (y b) hgt
              · rw [Set.indicator_of_notMem hgt]
        have hF_pw : ∀ᵐ y : Fin r → ℝ, Tendsto (fun n ↦ F n y) atTop (𝓝 (F_lim y)) := by
          refine Filter.Eventually.of_forall fun y ↦ ?_
          dsimp only [F, F_lim]
          by_cases hall : ∀ b : Fin r, y b ∈ I (gapBlockIndex d b)
          · refine Tendsto.const_mul _ ?_
            simp only [Matrix.det_apply, gramKernelMatrix_apply, Units.smul_def, zsmul_eq_mul]
            refine tendsto_finsetSum Finset.univ fun π _ ↦ Tendsto.const_mul _
              (tendsto_finsetProd Finset.univ fun b _ ↦
                hconv (y (π b)) (y b) (hI_sub _ (hall (π b))) (hI_sub _ (hall b)))
          · push Not at hall; obtain ⟨b₀, hb₀⟩ := hall
            have h0 : ∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ b₀) (Set.indicator_of_notMem hb₀ _)
            simp [h0]
        exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence B_dom
          (Filter.Eventually.of_forall hF_meas) hF_bound hB_int hF_pw
      · simp_rw [ite_eq_right hmd]; exact tendsto_const_nhds
    have hterm_bound : ∀ᶠ n in atTop, ∀ d : Fin p → ℕ, ‖f n d‖ ≤ bound d := by
      filter_upwards [hdom] with n hn d
      dsimp only [f, bound]
      by_cases hmd : ∀ j, m j ≤ d j
      · rw [ite_eq_left hmd, ite_eq_left hmd, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
        have hcoeff : ∏ j : Fin p, |(-1 : ℝ) ^ (d j - m j) /
            (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)| =
            ∏ j : Fin p, (1 : ℝ) / (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ) :=
          Finset.prod_congr rfl fun j _ ↦ by
            rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [hcoeff]
        let r := ∑ j : Fin p, d j
        have hint_le : |∫ y : Fin r → ℝ,
            (∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
            (gramKernelMatrix (gramKernel (φ n)) y).det| ≤ ∏ j : Fin p, C ^ (d j) := by
          have hnonneg : ∀ y : Fin r → ℝ, 0 ≤
              (∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
              (gramKernelMatrix (gramKernel (φ n)) y).det := fun y ↦
            mul_nonneg (Finset.prod_nonneg fun b _ ↦ by
              by_cases h : y b ∈ I (gapBlockIndex d b) <;> simp [h])
              (det_gramKernelMatrix_nonneg (φ n) y)
          rw [abs_of_nonneg (integral_nonneg hnonneg)]
          have hle_pw : ∀ y : Fin r → ℝ,
              (∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
              (gramKernelMatrix (gramKernel (φ n)) y).det ≤
              ∏ b : Fin r, (Set.Ioi a).indicator g (y b) := fun y ↦ by
            by_cases hall : ∀ b : Fin r, y b ∈ I (gapBlockIndex d b)
            · have h1 : ∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b) = 1 :=
                Finset.prod_eq_one fun b _ ↦ Set.indicator_of_mem (hall b) _
              rw [h1, one_mul]
              exact (det_gramKernelMatrix_le_prod_diag (φ n) y).trans
                (Finset.prod_le_prod₀ (fun b _ ↦ gramKernel_diag_nonneg (φ n) (y b)) fun b _ ↦ by
                  have hgt : a < y b := hI_sub _ (hall b)
                  rw [Set.indicator_of_mem hgt]; exact hn (y b) hgt)
            · push Not at hall; obtain ⟨b₀, hb₀⟩ := hall
              have h0 : ∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b) = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ b₀) (Set.indicator_of_notMem hb₀ _)
              rw [h0, zero_mul]
              exact Finset.prod_nonneg fun b _ ↦ by
                by_cases hgt : y b ∈ Set.Ioi a
                · rw [Set.indicator_of_mem hgt]; exact hg_nonneg (y b) hgt
                · rw [Set.indicator_of_notMem hgt]
          have hint_lhs : Integrable (fun y : Fin r → ℝ ↦
              (∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
              (gramKernelMatrix (gramKernel (φ n)) y).det) volume :=
            (Integrable.fintype_prod_dep fun (_ : Fin r) ↦ hg_pos_int).mono'
              (((Finset.measurable_prod _ fun b : Fin r ↦ fun _ ↦
                (measurable_const.indicator (hIm (gapBlockIndex d b))).comp
                  (measurable_pi_apply b)).aestronglyMeasurable).mul
                (aestronglyMeasurable_det_gramKernel (hL2 n)))
              (Filter.Eventually.of_forall fun y ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg y)]; exact hle_pw y)
          calc ∫ y : Fin r → ℝ,
                (∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
                (gramKernelMatrix (gramKernel (φ n)) y).det
              ≤ ∫ y : Fin r → ℝ, ∏ b : Fin r, (Set.Ioi a).indicator g (y b) :=
                integral_mono hint_lhs (Integrable.fintype_prod_dep fun _ ↦ hg_pos_int) hle_pw
            _ = C ^ r := by
                simpa only [Fintype.card_fin] using
                  MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin r)
                    (fun u ↦ (Set.Ioi a).indicator g u)
            _ = ∏ j : Fin p, C ^ (d j) := by rw [Finset.prod_pow_eq_pow_sum]
        calc (∏ j : Fin p, (1 : ℝ) / (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
              |∫ y : Fin r → ℝ,
                (∏ b : Fin r, (I (gapBlockIndex d b)).indicator (1 : ℝ → ℝ) (y b)) *
                (gramKernelMatrix (gramKernel (φ n)) y).det|
            ≤ (∏ j : Fin p, (1 : ℝ) / (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ)) *
              (∏ j : Fin p, C ^ (d j)) :=
              mul_le_mul_of_nonneg_left hint_le (Finset.prod_nonneg fun _ _ ↦ by positivity)
          _ = ∏ j : Fin p, C ^ (d j) / (((m j).factorial * (d j - m j).factorial : ℕ) : ℝ) := by
              rw [← Finset.prod_mul_distrib]
              exact Finset.prod_congr rfl fun j _ ↦ by ring
      · rw [ite_eq_right hmd, ite_eq_right hmd, norm_zero]
    refine ⟨∑' d : Fin p → ℕ, f_lim d, ?_⟩
    exact (tendsto_tsum_of_dominated_convergence hsum_bound hterm_conv hterm_bound).congr fun n ↦
      (integral_indicator_occ_eq_tsum (hL2 n) (hortho n) hIm hdisj m).symm
  choose L_m hL_m using hconv_m
  refine ⟨∑ m ∈ validOcc, L_m m, ?_⟩
  exact (tendsto_finsetSum validOcc fun m _ ↦ hL_m m).congr fun n ↦ (hgap_sum n).symm

/-- Monotonicity and **uniform boundary anti-concentration** for determinantal gap probabilities:
`0 ≤ detGapProb φ (s + δ) - detGapProb φ (s - δ) ≤ ∑ r, ∫_{(s_r - δ, s_r + δ]} K(u, u) du`. -/
theorem detGapProb_sub_le_sum_integral_diag {N k : ℕ} {φ : Fin N → ℝ → ℝ}
    (hL2 : ∀ j, MemLp (φ j) 2 volume)
    (hortho : ∀ j k, ∫ x, φ j x * φ k x = if j = k then 1 else 0)
    (s : Fin k → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    0 ≤ detGapProb φ (fun r ↦ s r + δ) - detGapProb φ (fun r ↦ s r - δ) ∧
      detGapProb φ (fun r ↦ s r + δ) - detGapProb φ (fun r ↦ s r - δ) ≤
        ∑ r : Fin k, ∫ u in Set.Ioc (s r - δ) (s r + δ), gramKernel φ u u := by
  let E_hi : Set (Fin N → ℝ) := detGapEvent (fun r ↦ s r + δ)
  let E_lo : Set (Fin N → ℝ) := detGapEvent (fun r ↦ s r - δ)
  have hsub : E_lo ⊆ E_hi := fun x hx r ↦
    le_trans (Finset.card_le_card fun i hi ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; linarith) (hx r)
  have hmeas_event : ∀ t : Fin k → ℝ, MeasurableSet (detGapEvent (N := N) t) := fun t ↦ by
    have hset : detGapEvent (N := N) t =
        ⋂ r : Fin k, (fun x : Fin N → ℝ ↦
          ∑ i : Fin N, (Set.Ioi (t r)).indicator (1 : ℝ → ℝ) (x i)) ⁻¹' Set.Iic (r.val : ℝ) := by
      ext x
      simp only [detGapEvent, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic]
      refine forall_congr' fun r ↦ ?_
      have hsum : ∑ i : Fin N, (Set.Ioi (t r)).indicator (1 : ℝ → ℝ) (x i) =
          (upperCount x (t r) : ℝ) := by
        unfold upperCount
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ t r < x i)]
        have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ t r < x i),
            (Set.Ioi (t r)).indicator (1 : ℝ → ℝ) (x i) =
            ((Finset.univ.filter fun i : Fin N ↦ t r < x i).card : ℝ) := by
          have hcongr : ∀ i ∈ Finset.univ.filter (fun i : Fin N ↦ t r < x i),
              (Set.Ioi (t r)).indicator (1 : ℝ → ℝ) (x i) = 1 := fun i hi ↦
            Set.indicator_of_mem (Finset.mem_filter.mp hi).2 _
          rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
        have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ ¬ t r < x i),
            (Set.Ioi (t r)).indicator (1 : ℝ → ℝ) (x i) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (Finset.mem_filter.mp hi).2 _
        rw [h1, h0, add_zero]
      rw [hsum, Nat.cast_le]
    rw [hset]
    exact MeasurableSet.iInter fun r ↦ (Finset.measurable_sum _ fun i _ ↦
      (measurable_const.indicator measurableSet_Ioi).comp (measurable_pi_apply i)) measurableSet_Iic
  have hint_hi : Integrable (E_hi.indicator (detDensity φ)) volume :=
    (integrable_detDensity hL2).indicator (hmeas_event _)
  have hint_lo : Integrable (E_lo.indicator (detDensity φ)) volume :=
    (integrable_detDensity hL2).indicator (hmeas_event _)
  constructor
  · rw [sub_nonneg]
    exact integral_mono hint_lo hint_hi fun x ↦ by
      by_cases hx : x ∈ E_lo
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hsub hx)]
      · rw [Set.indicator_of_notMem hx]
        by_cases hx' : x ∈ E_hi
        · rw [Set.indicator_of_mem hx']; exact detDensity_nonneg φ x
        · rw [Set.indicator_of_notMem hx']
  · have hdiff : detGapProb φ (fun r ↦ s r + δ) - detGapProb φ (fun r ↦ s r - δ) =
        ∫ x : Fin N → ℝ, (E_hi \ E_lo).indicator (detDensity φ) x := by
      unfold detGapProb
      rw [← integral_sub hint_hi hint_lo]
      congr 1; funext x
      by_cases h1 : x ∈ E_hi <;> by_cases h2 : x ∈ E_lo
      · simp [h1, h2]
      · simp [h1, h2]
      · exact absurd (hsub h2) h1
      · simp [h1, h2]
    rw [hdiff]
    have hind_nonneg : ∀ (r : Fin k) (u : ℝ),
        0 ≤ (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) u := fun r u ↦ by
      by_cases h : u ∈ Set.Ioc (s r - δ) (s r + δ) <;> simp [h]
    have hpw : ∀ x : Fin N → ℝ, (E_hi \ E_lo).indicator (detDensity φ) x ≤
        ∑ r : Fin k, (∑ i : Fin N, (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i)) *
          detDensity φ x := by
      intro x
      by_cases hx : x ∈ E_hi \ E_lo
      · rw [Set.indicator_of_mem hx]
        have hnot : ¬ ∀ r : Fin k, upperCount x (s r - δ) ≤ r.val := hx.2
        push Not at hnot
        obtain ⟨r₀, hr₀⟩ := hnot
        have hhi : upperCount x (s r₀ + δ) ≤ r₀.val := hx.1 r₀
        have hlt_card : (Finset.univ.filter fun i : Fin N ↦ s r₀ + δ < x i).card <
            (Finset.univ.filter fun i : Fin N ↦ s r₀ - δ < x i).card := lt_of_le_of_lt hhi hr₀
        have hex : ∃ i : Fin N, s r₀ - δ < x i ∧ x i ≤ s r₀ + δ := by
          by_contra hall; push Not at hall
          have hsub' : (Finset.univ.filter fun i : Fin N ↦ s r₀ - δ < x i) ⊆
              (Finset.univ.filter fun i : Fin N ↦ s r₀ + δ < x i) := fun i hi ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
            exact hall i hi
          exact not_le_of_gt hlt_card (Finset.card_le_card hsub')
        obtain ⟨i₀, hi₀⟩ := hex
        have h1_le : (1 : ℝ) ≤ ∑ r : Fin k, ∑ i : Fin N,
            (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i) := by
          calc (1 : ℝ) = (Set.Ioc (s r₀ - δ) (s r₀ + δ)).indicator (1 : ℝ → ℝ) (x i₀) := by
                simpa using (Set.indicator_of_mem hi₀ (1 : ℝ → ℝ)).symm
            _ ≤ ∑ i : Fin N, (Set.Ioc (s r₀ - δ) (s r₀ + δ)).indicator (1 : ℝ → ℝ) (x i) :=
                Finset.single_le_sum (fun i _ ↦ hind_nonneg r₀ (x i)) (Finset.mem_univ i₀)
            _ ≤ ∑ r : Fin k, ∑ i : Fin N,
                (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i) :=
                Finset.single_le_sum (f := fun r : Fin k ↦ ∑ i : Fin N,
                  (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i))
                  (fun r _ ↦ Finset.sum_nonneg fun i _ ↦ hind_nonneg r (x i)) (Finset.mem_univ r₀)
        rw [← Finset.sum_mul]
        calc detDensity φ x = 1 * detDensity φ x := (one_mul _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right h1_le (detDensity_nonneg φ x)
      · rw [Set.indicator_of_notMem hx]
        exact Finset.sum_nonneg fun r _ ↦ mul_nonneg
          (Finset.sum_nonneg fun i _ ↦ hind_nonneg r (x i)) (detDensity_nonneg φ x)
    have hint_r : ∀ r : Fin k, Integrable (fun x : Fin N → ℝ ↦
        (∑ i : Fin N, (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i)) *
          detDensity φ x) volume := fun r ↦ by
      have hmeas : Measurable (fun x : Fin N → ℝ ↦
          ∑ i : Fin N, (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i)) :=
        Finset.measurable_sum _ fun i _ ↦
          (measurable_const.indicator measurableSet_Ioc).comp (measurable_pi_apply i)
      exact Integrable.bdd_mul (integrable_detDensity hL2) hmeas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hind_nonneg r (x i))]
          calc ∑ i : Fin N, (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i)
              ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
                by_cases h : x i ∈ Set.Ioc (s r - δ) (s r + δ) <;> simp [h]
            _ = (N : ℝ) := by simp)
    calc ∫ x : Fin N → ℝ, (E_hi \ E_lo).indicator (detDensity φ) x
        ≤ ∫ x : Fin N → ℝ, ∑ r : Fin k,
            (∑ i : Fin N, (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i)) *
              detDensity φ x :=
          integral_mono ((integrable_detDensity hL2).indicator
            ((hmeas_event _).diff (hmeas_event _)))
            (integrable_finsetSum Finset.univ fun r _ ↦ hint_r r) hpw
      _ = ∑ r : Fin k, ∫ x : Fin N → ℝ,
            (∑ i : Fin N, (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i)) *
              detDensity φ x := integral_finsetSum Finset.univ fun r _ ↦ hint_r r
      _ = ∑ r : Fin k, ∫ u in Set.Ioc (s r - δ) (s r + δ), gramKernel φ u u := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          let g₁ : Fin 1 → ℝ → ℝ := fun _ ↦ (Set.Ioc (s r - δ) (s r + δ)).indicator 1
          have h1 := integral_sum_emb_mul_detDensity (r := 1) hL2 hortho
            (g := g₁) (fun _ ↦ measurable_const.indicator measurableSet_Ioc)
            (fun _ ↦ ⟨1, fun u ↦ by by_cases h : u ∈ Set.Ioc (s r - δ) (s r + δ) <;> simp [g₁, h]⟩)
          have hLHS1 : ∀ x : Fin N → ℝ,
              (∑ ι : Fin 1 ↪ Fin N, ∏ a : Fin 1, g₁ a (x (ι a))) =
              ∑ i : Fin N, (Set.Ioc (s r - δ) (s r + δ)).indicator (1 : ℝ → ℝ) (x i) := fun x ↦ by
            simp only [Fin.prod_univ_one, g₁]
            refine Finset.sum_bij (fun ι _ ↦ ι 0) (fun _ _ ↦ Finset.mem_univ _)
              (fun ι₁ _ ι₂ _ h ↦ Function.Embedding.ext fun a ↦ by rw [Fin.eq_zero a]; exact h)
              (fun i _ ↦ ⟨⟨fun _ ↦ i, fun a b _ ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]⟩,
                Finset.mem_univ _, rfl⟩)
              (fun _ _ ↦ rfl)
          simp_rw [← hLHS1]
          rw [h1]
          have hmp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
          rw [← integral_indicator measurableSet_Ioc, ← hmp.integral_comp']
          congr 1; funext y
          simp only [MeasurableEquiv.funUnique_apply, Fin.prod_univ_one, Matrix.det_fin_one,
            gramKernelMatrix_apply, g₁]
          by_cases h : y 0 ∈ Set.Ioc (s r - δ) (s r + δ) <;> simp [h]

end ProbabilityTheory
