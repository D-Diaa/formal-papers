module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

/-!
# $p$-Biased Fourier–Walsh Analysis on the Hypercube

Fourier–Walsh expansion on the $p$-biased hypercube $(\mathcal{P}(X), \mu_p)$, coordinate
splitting identities, Parseval's identity, the Bonami–Beckner noise operator $T_\rho$, and
higher-order discrete $p$-biased derivatives $D_S$.

## Main declarations

- `BooleanFunction.GlobalHypercontractivity.pBiasedExpect`,
  `BooleanFunction.GlobalHypercontractivity.pBiasedChar`,
  `BooleanFunction.GlobalHypercontractivity.pBiasedBasis`,
  `BooleanFunction.GlobalHypercontractivity.pBiasedFourierCoeff`,
  `BooleanFunction.GlobalHypercontractivity.pBiasedNoise`,
  `BooleanFunction.GlobalHypercontractivity.pBiasedDeriv`
- `BooleanFunction.GlobalHypercontractivity.pBiasedBasis_orthonormal`,
  `BooleanFunction.GlobalHypercontractivity.pBiasedFourier_expansion`,
  `BooleanFunction.GlobalHypercontractivity.pBiasedParseval`,
  `BooleanFunction.GlobalHypercontractivity.pBiasedDeriv_eq_combinatorial`
-/

@[expose] public section
noncomputable section

namespace BooleanFunction.GlobalHypercontractivity

/-! ### $p$-Biased Expectation and Coordinate Splitting -/

section PBiasedExpect

variable {X : Type*} [Fintype X]

/-- The $p$-biased expectation $\mathbb{E}_p[g] := \sum_{A \subseteq X} w_p(A)\, g(A)$. -/
def pBiasedExpect (p : ℝ) (g : Finset X → ℝ) : ℝ :=
  ∑ A : Finset X, pBiasedWeight p A * g A

lemma pBiasedExpect_def (p : ℝ) (g : Finset X → ℝ) :
    pBiasedExpect p g = ∑ A : Finset X, pBiasedWeight p A * g A := rfl

@[simp] lemma pBiasedExpect_zero (p : ℝ) :
    pBiasedExpect (X := X) p (fun _ ↦ 0) = 0 := by
  simp [pBiasedExpect_def]

@[simp] lemma pBiasedExpect_const (p c : ℝ) :
    pBiasedExpect (X := X) p (fun _ ↦ c) = c := by
  rw [pBiasedExpect_def, ← Finset.sum_mul, sum_pBiasedWeight_eq_one, one_mul]

lemma pBiasedExpect_add (p : ℝ) (g h : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ g A + h A) = pBiasedExpect p g + pBiasedExpect p h := by
  simp only [pBiasedExpect_def, mul_add, Finset.sum_add_distrib]

lemma pBiasedExpect_sub (p : ℝ) (g h : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ g A - h A) = pBiasedExpect p g - pBiasedExpect p h := by
  simp only [pBiasedExpect_def, mul_sub, Finset.sum_sub_distrib]

lemma pBiasedExpect_mul_left (p c : ℝ) (g : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ c * g A) = c * pBiasedExpect p g := by
  simp only [pBiasedExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ ↦ by ring

lemma pBiasedExpect_sum {ι : Type*} (s : Finset ι) (p : ℝ) (f : ι → Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ ∑ i ∈ s, f i A) = ∑ i ∈ s, pBiasedExpect p (f i) := by
  simp only [pBiasedExpect_def, Finset.mul_sum]
  exact Finset.sum_comm

lemma pBiasedExpect_congr {p : ℝ} {g h : Finset X → ℝ} (hgh : ∀ A, g A = h A) :
    pBiasedExpect p g = pBiasedExpect p h :=
  Finset.sum_congr rfl fun A _ ↦ by rw [hgh A]

lemma pBiasedExpect_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {g : Finset X → ℝ}
    (hg : ∀ A, 0 ≤ g A) : 0 ≤ pBiasedExpect p g :=
  Finset.sum_nonneg fun A _ ↦ mul_nonneg (pBiasedWeight_nonneg hp A) (hg A)

lemma pBiasedExpect_mono {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {g h : Finset X → ℝ}
    (hgh : ∀ A, g A ≤ h A) : pBiasedExpect p g ≤ pBiasedExpect p h :=
  Finset.sum_le_sum fun A _ ↦ mul_le_mul_of_nonneg_left (hgh A) (pBiasedWeight_nonneg hp A)

lemma pBiasedExpect_indicator (p : ℝ) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    pBiasedExpect p (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) = pBiasedMeasure p ℱ := by
  rw [pBiasedExpect_def, pBiasedMeasure_def]
  exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ ℱ <;> simp [hA]

lemma pBiasedExpect_cauchy_schwarz {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (u v : Finset X → ℝ) :
    (pBiasedExpect p (fun A ↦ u A * v A)) ^ 2 ≤
      pBiasedExpect p (fun A ↦ (u A) ^ 2) * pBiasedExpect p (fun A ↦ (v A) ^ 2) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  set a : ℝ := pBiasedExpect p (fun A ↦ (u A) ^ 2)
  set b : ℝ := pBiasedExpect p (fun A ↦ u A * v A)
  set c : ℝ := pBiasedExpect p (fun A ↦ (v A) ^ 2)
  have ha : 0 ≤ a := pBiasedExpect_nonneg hpIcc fun A ↦ sq_nonneg (u A)
  rcases ha.eq_or_lt with ha0 | haPos
  · have hu0 : ∀ A : Finset X, u A = 0 := fun A ↦ by
      have hTerm : pBiasedWeight p A * (u A) ^ 2 ≤ a :=
        Finset.single_le_sum (f := fun B ↦ pBiasedWeight p B * (u B) ^ 2)
          (fun B _ ↦ mul_nonneg (pBiasedWeight_nonneg hpIcc B) (sq_nonneg _)) (Finset.mem_univ A)
      have hSq : (u A) ^ 2 ≤ 0 := by nlinarith [pBiasedWeight_pos hp A]
      exact sq_eq_zero_iff.mp (le_antisymm hSq (sq_nonneg _))
    have hb0 : b = 0 := by simp [b, hu0]
    rw [hb0, ← ha0]; norm_num
  · have hNonneg : 0 ≤ pBiasedExpect p (fun A ↦ (b * u A - a * v A) ^ 2) :=
      pBiasedExpect_nonneg hpIcc fun A ↦ sq_nonneg _
    have hExp : pBiasedExpect p (fun A ↦ (b * u A - a * v A) ^ 2) =
        b ^ 2 * a - 2 * a * b * b + a ^ 2 * c := by
      have hPt : ∀ A, (b * u A - a * v A) ^ 2 =
          b ^ 2 * (u A) ^ 2 - 2 * a * b * (u A * v A) + a ^ 2 * (v A) ^ 2 := fun A ↦ by ring
      rw [pBiasedExpect_congr hPt, pBiasedExpect_add, pBiasedExpect_sub,
        pBiasedExpect_mul_left, pBiasedExpect_mul_left, pBiasedExpect_mul_left]
    nlinarith

lemma pBiasedWeight_eq_prod [DecidableEq X] (p : ℝ) (A : Finset X) :
    pBiasedWeight p A = ∏ x : X, if x ∈ A then p else 1 - p := by
  rw [pBiasedWeight_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    show Finset.univ.filter (· ∈ A) = A by ext x; simp,
    show Finset.univ.filter (· ∉ A) = Finset.univ \ A by ext x; simp,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]

lemma pBiasedExpect_prod [DecidableEq X] (p : ℝ) (a b : X → ℝ) :
    pBiasedExpect p (fun A ↦ ∏ x : X, if x ∈ A then a x else b x) =
      ∏ x : X, (p * a x + (1 - p) * b x) := by
  rw [pBiasedExpect_def, Finset.prod_add]
  have hL : (∑ A : Finset X, pBiasedWeight p A * ∏ x : X, if x ∈ A then a x else b x) =
      ∑ A ∈ (Finset.univ : Finset X).powerset,
        (∏ x ∈ A, (p * a x)) * ∏ x ∈ Finset.univ \ A, ((1 - p) * b x) := by
    rw [Finset.powerset_univ]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [pBiasedWeight_eq_prod, ← Finset.prod_mul_distrib,
      show (∏ x : X, (if x ∈ A then p else 1 - p) * (if x ∈ A then a x else b x)) =
          ∏ x : X, if x ∈ A then p * a x else (1 - p) * b x from
        Finset.prod_congr rfl fun x _ ↦ by by_cases hx : x ∈ A <;> simp [hx],
      Finset.prod_ite,
      show Finset.univ.filter (· ∈ A) = A by ext x; simp,
      show Finset.univ.filter (· ∉ A) = Finset.univ \ A by ext x; simp]
  exact hL

omit [Fintype X] in
private lemma sum_powerset_insert [DecidableEq X] {x : X} {U : Finset X} (hxU : x ∉ U)
    (f : Finset X → ℝ) :
    ∑ S ∈ (insert x U).powerset, f S =
      ∑ S ∈ U.powerset, f S + ∑ S ∈ U.powerset, f (insert x S) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hx1 : x ∉ S₁ := fun h ↦ hxU (Finset.mem_powerset.mp hS₁ h)
    have hx2 : x ∉ S₂ := fun h ↦ hxU (Finset.mem_powerset.mp hS₂ h)
    have hEr := congrArg (·.erase x) hEq
    simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using hEr
  · rw [Finset.disjoint_left]
    intro S hS hIm
    rw [Finset.mem_image] at hIm
    obtain ⟨S', _, rfl⟩ := hIm
    exact hxU (Finset.mem_powerset.mp hS (Finset.mem_insert_self x S'))

private lemma sum_finset_split_coord [DecidableEq X] (x : X) (h : Finset X → ℝ) :
    ∑ A : Finset X, h A =
      ∑ A ∈ Finset.univ.filter (x ∉ ·), (h (insert x A) + h A) := by
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (x ∈ ·)) h,
    Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_nbij (fun A ↦ A.erase x) ?_ ?_ ?_ ?_
  · intro A _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, ne_eq, not_true_eq_false, false_and, not_false_eq_true]
  · intro A₁ hA₁ A₂ hA₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA₁ hA₂
    dsimp only at hEq
    rw [← Finset.insert_erase hA₁, ← Finset.insert_erase hA₂, hEq]
  · intro A hA
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hA
    exact ⟨insert x A, by simp, Finset.erase_insert hA⟩
  · intro A hA
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hA
    rw [Finset.insert_erase hA]

private lemma pBiasedWeight_insert_add_self [DecidableEq X] (p : ℝ) {x : X} {A : Finset X}
    (hx : x ∉ A) :
    let w₀ : ℝ := p ^ A.card * (1 - p) ^ (Fintype.card X - (A.card + 1))
    pBiasedWeight p (insert x A) = p * w₀ ∧
      pBiasedWeight p A = (1 - p) * w₀ ∧
      pBiasedWeight p (insert x A) + pBiasedWeight p A = w₀ := by
  dsimp only
  have hLt : A.card < Fintype.card X := by
    have hSub : A ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ A, fun hEq ↦ hx (hEq ▸ Finset.mem_univ x)⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hSub
  have hSubEq : Fintype.card X - A.card = (Fintype.card X - (A.card + 1)) + 1 := by omega
  have h1 : pBiasedWeight p (insert x A) =
      p * (p ^ A.card * (1 - p) ^ (Fintype.card X - (A.card + 1))) := by
    rw [pBiasedWeight_def, Finset.card_insert_of_notMem hx, pow_succ']; ring
  have h2 : pBiasedWeight p A =
      (1 - p) * (p ^ A.card * (1 - p) ^ (Fintype.card X - (A.card + 1))) := by
    rw [pBiasedWeight_def, hSubEq, pow_succ']; ring
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; ring

lemma pBiasedExpect_split_coord [DecidableEq X] (p : ℝ) (x : X) (g : Finset X → ℝ) :
    pBiasedExpect p g =
      p * pBiasedExpect p (fun A ↦ g (insert x A)) +
      (1 - p) * pBiasedExpect p (fun A ↦ g (A.erase x)) := by
  simp only [pBiasedExpect_def, sum_finset_split_coord x, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  have hx : x ∉ A := (Finset.mem_filter.mp hA).2
  obtain ⟨h1, h2, _⟩ := pBiasedWeight_insert_add_self p hx
  simp only [Finset.insert_idem, Finset.erase_insert hx, Finset.erase_eq_of_notMem hx]
  rw [h1, h2]; ring

lemma pBiasedExpect_disjoint_mul [DecidableEq X] (p : ℝ) (B : Finset X) (g : Finset X → ℝ)
    (hg : ∀ A, g A = g (A \ B)) :
    pBiasedExpect p (fun A ↦ if Disjoint A B then g A else 0) =
      (1 - p) ^ B.card * pBiasedExpect p g := by
  induction B using Finset.induction_on generalizing g with
  | empty => simp
  | @insert x B hxB ih =>
    have hgB : ∀ A, g A = g (A \ B) := fun A ↦ by
      rw [hg A, hg (A \ B)]
      congr 1; ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]; tauto
    have hgEr : ∀ A, g (A.erase x) = g A := fun A ↦ by
      rw [hg (A.erase x), hg A]
      congr 1; ext y; by_cases hy : y = x <;> simp [hy]
    rw [pBiasedExpect_split_coord p x]
    have hIns : pBiasedExpect p (fun A ↦ if Disjoint (insert x A) (insert x B) then
        g (insert x A) else 0) = 0 := by
      rw [pBiasedExpect_congr (h := fun _ ↦ 0) fun A ↦ by
        simp [Finset.disjoint_insert_left]]
      exact pBiasedExpect_zero p
    have hEr : pBiasedExpect p (fun A ↦ if Disjoint (A.erase x) (insert x B) then
        g (A.erase x) else 0) =
        pBiasedExpect p (fun A ↦ if Disjoint A B then g A else 0) := by
      refine pBiasedExpect_congr fun A ↦ ?_
      have hDisj : Disjoint (A.erase x) (insert x B) ↔ Disjoint A B := by
        simp only [Finset.disjoint_left, Finset.mem_erase, Finset.mem_insert]
        constructor
        · intro h y hyA hyB
          have hyx : y ≠ x := fun hEq ↦ hxB (hEq ▸ hyB)
          exact h ⟨hyx, hyA⟩ (Or.inr hyB)
        · rintro h y ⟨hyx, hyA⟩ (rfl | hyB)
          · exact hyx rfl
          · exact h hyA hyB
      rw [if_congr hDisj (hgEr A) rfl]
    rw [hIns, mul_zero, zero_add, hEr, ih g hgB, Finset.card_insert_of_notMem hxB, pow_succ']
    ring

end PBiasedExpect

/-! ### $p$-Biased Fourier–Walsh Basis, Inversion, and Parseval -/

section PBiasedFourier

variable {X : Type*} [DecidableEq X]

/-- The $p$-biased single-coordinate character $\chi_x(A) = (\mathbf{1}_{x \in A} - p) /
\sqrt{p(1-p)}$. -/
def pBiasedChar (p : ℝ) (x : X) (A : Finset X) : ℝ :=
  ((if x ∈ A then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p))

lemma pBiasedChar_def (p : ℝ) (x : X) (A : Finset X) :
    pBiasedChar p x A = ((if x ∈ A then (1 : ℝ) else 0) - p) / Real.sqrt (p * (1 - p)) := rfl

lemma pBiasedChar_of_mem {p : ℝ} {x : X} {A : Finset X} (hx : x ∈ A) :
    pBiasedChar p x A = (1 - p) / Real.sqrt (p * (1 - p)) := by
  simp [pBiasedChar_def, hx]

lemma pBiasedChar_of_notMem {p : ℝ} {x : X} {A : Finset X} (hx : x ∉ A) :
    pBiasedChar p x A = -p / Real.sqrt (p * (1 - p)) := by
  simp [pBiasedChar_def, hx]

/-- The $p$-biased Walsh basis character $\phi_S(A) = \prod_{x \in S} \chi_x(A)$. -/
def pBiasedBasis (p : ℝ) (S A : Finset X) : ℝ :=
  ∏ x ∈ S, pBiasedChar p x A

lemma pBiasedBasis_def (p : ℝ) (S A : Finset X) :
    pBiasedBasis p S A = ∏ x ∈ S, pBiasedChar p x A := rfl

@[simp] lemma pBiasedBasis_empty (p : ℝ) (A : Finset X) :
    pBiasedBasis p ∅ A = 1 := by
  simp [pBiasedBasis_def]

@[simp] lemma pBiasedBasis_singleton (p : ℝ) (x : X) (A : Finset X) :
    pBiasedBasis p {x} A = pBiasedChar p x A := by
  simp [pBiasedBasis_def]

lemma pBiasedBasis_insert {p : ℝ} {x : X} {S : Finset X} (hx : x ∉ S) (A : Finset X) :
    pBiasedBasis p (insert x S) A = pBiasedChar p x A * pBiasedBasis p S A := by
  rw [pBiasedBasis_def, Finset.prod_insert hx, pBiasedBasis_def]

lemma pBiasedBasis_congr_inter {p : ℝ} {S A B : Finset X} (h : ∀ x ∈ S, x ∈ A ↔ x ∈ B) :
    pBiasedBasis p S A = pBiasedBasis p S B :=
  Finset.prod_congr rfl fun x hx ↦ by simp [pBiasedChar_def, h x hx]

variable [Fintype X]

/-- The $p$-biased Fourier coefficient $\hat{g}(S) = \mathbb{E}_p[g \cdot \phi_S]$. -/
def pBiasedFourierCoeff (p : ℝ) (g : Finset X → ℝ) (S : Finset X) : ℝ :=
  pBiasedExpect p (fun A ↦ g A * pBiasedBasis p S A)

lemma pBiasedFourierCoeff_def (p : ℝ) (g : Finset X → ℝ) (S : Finset X) :
    pBiasedFourierCoeff p g S = pBiasedExpect p (fun A ↦ g A * pBiasedBasis p S A) := rfl

@[simp] lemma pBiasedFourierCoeff_empty (p : ℝ) (g : Finset X → ℝ) :
    pBiasedFourierCoeff p g ∅ = pBiasedExpect p g := by
  simp [pBiasedFourierCoeff_def]

lemma pBiasedBasis_orthonormal {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (S T : Finset X) :
    pBiasedExpect p (fun A ↦ pBiasedBasis p S A * pBiasedBasis p T A) =
      if S = T then 1 else 0 := by
  have hσSq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) :=
    Real.sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  set σ : ℝ := Real.sqrt (p * (1 - p))
  let a : X → ℝ := fun x ↦ (if x ∈ S then (1 - p) / σ else 1) * (if x ∈ T then (1 - p) / σ else 1)
  let b : X → ℝ := fun x ↦ (if x ∈ S then -p / σ else 1) * (if x ∈ T then -p / σ else 1)
  have hProd : ∀ A : Finset X, pBiasedBasis p S A * pBiasedBasis p T A =
      ∏ x : X, if x ∈ A then a x else b x := fun A ↦ by
    have hS : pBiasedBasis p S A = ∏ x : X, if x ∈ S then pBiasedChar p x A else 1 := by
      rw [pBiasedBasis_def, Finset.prod_ite, Finset.prod_const_one, mul_one,
        show Finset.univ.filter (· ∈ S) = S by ext x; simp]
    have hT : pBiasedBasis p T A = ∏ x : X, if x ∈ T then pBiasedChar p x A else 1 := by
      rw [pBiasedBasis_def, Finset.prod_ite, Finset.prod_const_one, mul_one,
        show Finset.univ.filter (· ∈ T) = T by ext x; simp]
    rw [hS, hT, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hxA : x ∈ A
    · simp [a, hxA, pBiasedChar_of_mem hxA, σ]
    · simp [b, hxA, pBiasedChar_of_notMem hxA, σ]
  rw [pBiasedExpect_congr hProd, pBiasedExpect_prod]
  have hFactor : ∀ x : X, p * a x + (1 - p) * b x = if (x ∈ S ↔ x ∈ T) then 1 else 0 := fun x ↦ by
    by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;> simp only [a, b, hxS, hxT, ↓reduceIte,
      true_iff, false_iff, not_true_eq_false, iff_self]
    · have h1 : p * ((1 - p) / σ * ((1 - p) / σ)) + (1 - p) * (-p / σ * (-p / σ)) =
          p * (1 - p) / σ ^ 2 := by ring
      rw [h1, hσSq, div_self (mul_pos hp.1 (sub_pos.mpr hp.2)).ne']
    · ring
    · ring
    · ring
  rw [Finset.prod_congr rfl fun x _ ↦ hFactor x]
  by_cases hST : S = T
  · subst hST; simp
  · simp only [hST, ↓reduceIte]
    have hDiff : ∃ x : X, ¬ (x ∈ S ↔ x ∈ T) := by
      by_contra hAll; push Not at hAll; exact hST (Finset.ext hAll)
    obtain ⟨x₀, hx₀⟩ := hDiff
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])

lemma pBiasedFourierCoeff_of_sum {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (c : Finset X → ℝ) (S : Finset X) :
    pBiasedFourierCoeff p (fun A ↦ ∑ T : Finset X, c T * pBiasedBasis p T A) S = c S := by
  rw [pBiasedFourierCoeff_def,
    pBiasedExpect_congr (fun A ↦ Finset.sum_mul Finset.univ _ (pBiasedBasis p S A)),
    pBiasedExpect_sum]
  rw [Finset.sum_eq_single S]
  · rw [pBiasedExpect_congr (fun A ↦ mul_assoc (c S) _ _), pBiasedExpect_mul_left,
      pBiasedBasis_orthonormal hp S S]; simp
  · intro T _ hTS
    rw [pBiasedExpect_congr (fun A ↦ mul_assoc (c T) _ _), pBiasedExpect_mul_left,
      pBiasedBasis_orthonormal hp T S]; simp [hTS]
  · intro hAbs; exact absurd (Finset.mem_univ S) hAbs

private lemma sum_pBiasedBasis_mul (p : ℝ) (A B : Finset X) :
    ∑ S : Finset X, pBiasedBasis p S B * pBiasedBasis p S A =
      ∏ x : X, (pBiasedChar p x B * pBiasedChar p x A + 1) := by
  rw [Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pBiasedBasis_def, pBiasedBasis_def, ← Finset.prod_mul_distrib, Finset.prod_const_one, mul_one]

/-- **Fourier–Walsh expansion** on $(\mathcal{P}(X), \mu_p)$: every $g : \mathcal{P}(X) \to
\mathbb{R}$ equals $\sum_S \hat{g}(S)\,\phi_S$. -/
theorem pBiasedFourier_expansion {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (g : Finset X → ℝ) (A : Finset X) :
    ∑ S : Finset X, pBiasedFourierCoeff p g S * pBiasedBasis p S A = g A := by
  have hσSq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) :=
    Real.sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hσNe : σ ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))).ne'
  have hSwap : (∑ S : Finset X, pBiasedFourierCoeff p g S * pBiasedBasis p S A) =
      ∑ B : Finset X, g B * (pBiasedWeight p B *
        ∑ S : Finset X, pBiasedBasis p S B * pBiasedBasis p S A) := by
    simp only [pBiasedFourierCoeff_def, pBiasedExpect_def, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hSwap, Finset.sum_eq_single A]
  · suffices hId : pBiasedWeight p A *
        ∑ S : Finset X, pBiasedBasis p S A * pBiasedBasis p S A = 1 by rw [hId, mul_one]
    rw [sum_pBiasedBasis_mul, pBiasedWeight_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun x _ ↦ ?_
    by_cases hx : x ∈ A
    · simp only [hx, ↓reduceIte, pBiasedChar_of_mem hx]
      have h1 : p * ((1 - p) / σ * ((1 - p) / σ) + 1) =
          (p * σ ^ 2 + p * (1 - p) ^ 2) / σ ^ 2 := by field_simp [hσNe]; ring
      rw [h1, hσSq]
      have hp0 : p ≠ 0 := hp.1.ne'; have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
      field_simp [hp0, h1p0]; ring
    · simp only [hx, ↓reduceIte, pBiasedChar_of_notMem hx]
      have h1 : (1 - p) * (-p / σ * (-p / σ) + 1) =
          ((1 - p) * σ ^ 2 + (1 - p) * p ^ 2) / σ ^ 2 := by field_simp [hσNe]; ring
      rw [h1, hσSq]
      have hp0 : p ≠ 0 := hp.1.ne'; have h1p0 : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
      field_simp [hp0, h1p0]; ring
  · intro B _ hBA
    suffices hZero : pBiasedWeight p B *
        ∑ S : Finset X, pBiasedBasis p S B * pBiasedBasis p S A = 0 by rw [hZero, mul_zero]
    rw [sum_pBiasedBasis_mul, pBiasedWeight_eq_prod, ← Finset.prod_mul_distrib]
    have hDiff : ∃ x : X, ¬ (x ∈ B ↔ x ∈ A) := by
      by_contra hAll; push Not at hAll; exact hBA (Finset.ext hAll)
    obtain ⟨x₀, hx₀⟩ := hDiff
    refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
    by_cases hxB : x₀ ∈ B
    · have hxA : x₀ ∉ A := fun h ↦ hx₀ ⟨fun _ ↦ h, fun _ ↦ hxB⟩
      simp only [hxB, ↓reduceIte, pBiasedChar_of_mem hxB, pBiasedChar_of_notMem hxA]
      have h1 : (1 - p) / σ * (-p / σ) + 1 = (σ ^ 2 - p * (1 - p)) / σ ^ 2 := by
        field_simp [hσNe]; ring
      rw [h1, hσSq]; simp
    · have hxA : x₀ ∈ A := by tauto
      simp only [hxB, ↓reduceIte, pBiasedChar_of_notMem hxB, pBiasedChar_of_mem hxA]
      have h1 : -p / σ * ((1 - p) / σ) + 1 = (σ ^ 2 - p * (1 - p)) / σ ^ 2 := by
        field_simp [hσNe]; ring
      rw [h1, hσSq]; simp
  · intro hAbs; exact absurd (Finset.mem_univ A) hAbs

/-- **Parseval / Plancherel identity** on $(\mathcal{P}(X), \mu_p)$:
$\mathbb{E}_p[g h] = \sum_S \hat{g}(S)\,\hat{h}(S)$. -/
theorem pBiasedParseval {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (g h : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ g A * h A) =
      ∑ S : Finset X, pBiasedFourierCoeff p g S * pBiasedFourierCoeff p h S := by
  have hExp : ∀ A : Finset X, g A * h A =
      ∑ S : Finset X, pBiasedFourierCoeff p g S * (h A * pBiasedBasis p S A) := fun A ↦ by
    rw [← pBiasedFourier_expansion hp g A, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [pBiasedExpect_congr hExp, pBiasedExpect_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [pBiasedExpect_mul_left, ← pBiasedFourierCoeff_def]

lemma pBiasedParseval_sq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (g : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ (g A) ^ 2) =
      ∑ S : Finset X, (pBiasedFourierCoeff p g S) ^ 2 := by
  simpa only [sq] using pBiasedParseval hp g g

/-! ### Noise Operator and Discrete $p$-Biased Derivatives -/

/-- The $p$-biased Bonami–Beckner noise operator
$(T_\rho g)(A) := \sum_S \rho^{|S|}\,\hat{g}(S)\,\phi_S(A)$. -/
def pBiasedNoise (p ρ : ℝ) (g : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ S : Finset X, ρ ^ S.card * pBiasedFourierCoeff p g S * pBiasedBasis p S A

lemma pBiasedNoise_def (p ρ : ℝ) (g : Finset X → ℝ) (A : Finset X) :
    pBiasedNoise p ρ g A =
      ∑ S : Finset X, ρ ^ S.card * pBiasedFourierCoeff p g S * pBiasedBasis p S A := rfl

lemma pBiasedFourierCoeff_pBiasedNoise {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (ρ : ℝ) (g : Finset X → ℝ) (S : Finset X) :
    pBiasedFourierCoeff p (pBiasedNoise p ρ g) S = ρ ^ S.card * pBiasedFourierCoeff p g S := by
  have hFun : pBiasedNoise p ρ g = fun A ↦
      ∑ T : Finset X, (ρ ^ T.card * pBiasedFourierCoeff p g T) * pBiasedBasis p T A :=
    funext (pBiasedNoise_def p ρ g)
  rw [hFun]
  exact pBiasedFourierCoeff_of_sum hp (fun T ↦ ρ ^ T.card * pBiasedFourierCoeff p g T) S

/-- The Fourier-normalized $p$-biased derivative
$D_S g(A) := \sum_{T \supseteq S} \hat{g}(T)\,\phi_{T \setminus S}(A)$. -/
def pBiasedDeriv (p : ℝ) (S : Finset X) (g : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ T ∈ Finset.univ.filter (S ⊆ ·), pBiasedFourierCoeff p g T * pBiasedBasis p (T \ S) A

lemma pBiasedDeriv_def (p : ℝ) (S : Finset X) (g : Finset X → ℝ) (A : Finset X) :
    pBiasedDeriv p S g A =
      ∑ T ∈ Finset.univ.filter (S ⊆ ·), pBiasedFourierCoeff p g T * pBiasedBasis p (T \ S) A := rfl

lemma pBiasedDeriv_eq_sum_disjoint (p : ℝ) (S : Finset X) (g : Finset X → ℝ) (A : Finset X) :
    pBiasedDeriv p S g A =
      ∑ U : Finset X,
        (if Disjoint U S then pBiasedFourierCoeff p g (U ∪ S) else 0) * pBiasedBasis p U A := by
  rw [pBiasedDeriv_def,
    show (∑ U : Finset X,
        (if Disjoint U S then pBiasedFourierCoeff p g (U ∪ S) else 0) * pBiasedBasis p U A) =
      ∑ U ∈ Finset.univ.filter (Disjoint · S),
        pBiasedFourierCoeff p g (U ∪ S) * pBiasedBasis p U A by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ ↦ by by_cases h : Disjoint U S <;> simp [h]]
  refine Finset.sum_nbij (fun T ↦ T \ S) ?_ ?_ ?_ ?_
  · intro T _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.sdiff_disjoint
  · intro T₁ hT₁ T₂ hT₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    dsimp only at hEq
    rw [← Finset.sdiff_union_of_subset hT₁, ← Finset.sdiff_union_of_subset hT₂, hEq]
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    exact ⟨U ∪ S, by simp, Finset.union_sdiff_cancel_right hU⟩
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [Finset.sdiff_union_of_subset hT]

lemma pBiasedFourierCoeff_pBiasedDeriv {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (S : Finset X) (g : Finset X → ℝ) (U : Finset X) :
    pBiasedFourierCoeff p (pBiasedDeriv p S g) U =
      if Disjoint U S then pBiasedFourierCoeff p g (U ∪ S) else 0 := by
  have hFun : pBiasedDeriv p S g = fun A ↦
      ∑ V : Finset X,
        (if Disjoint V S then pBiasedFourierCoeff p g (V ∪ S) else 0) * pBiasedBasis p V A :=
    funext (pBiasedDeriv_eq_sum_disjoint p S g)
  rw [hFun]
  exact pBiasedFourierCoeff_of_sum hp _ U

lemma pBiasedDeriv_normSq {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (S : Finset X) (g : Finset X → ℝ) :
    pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) =
      ∑ T ∈ Finset.univ.filter (S ⊆ ·), (pBiasedFourierCoeff p g T) ^ 2 := by
  rw [pBiasedParseval_sq hp]
  simp only [pBiasedFourierCoeff_pBiasedDeriv hp S g]
  rw [show (∑ U : Finset X, (if Disjoint U S then pBiasedFourierCoeff p g (U ∪ S) else 0) ^ 2) =
      ∑ U ∈ Finset.univ.filter (Disjoint · S), (pBiasedFourierCoeff p g (U ∪ S)) ^ 2 by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ ↦ by by_cases h : Disjoint U S <;> simp [h]]
  symm
  refine Finset.sum_nbij (fun T ↦ T \ S) ?_ ?_ ?_ ?_
  · intro T _; simp [Finset.sdiff_disjoint]
  · intro T₁ hT₁ T₂ hT₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    dsimp only at hEq
    rw [← Finset.sdiff_union_of_subset hT₁, ← Finset.sdiff_union_of_subset hT₂, hEq]
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU
    exact ⟨U ∪ S, by simp, Finset.union_sdiff_cancel_right hU⟩
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
    rw [Finset.sdiff_union_of_subset hT]

lemma pBiasedDeriv_empty {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (g : Finset X → ℝ) (A : Finset X) :
    pBiasedDeriv p ∅ g A = g A := by
  rw [pBiasedDeriv_def]
  simpa using pBiasedFourier_expansion hp g A

lemma pBiasedDeriv_singleton {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (x : X) (g : Finset X → ℝ) (A : Finset X) :
    pBiasedDeriv p {x} g A = Real.sqrt (p * (1 - p)) * (g (insert x A) - g (A.erase x)) := by
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hσNe : σ ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))).ne'
  rw [← pBiasedFourier_expansion hp g (insert x A), ← pBiasedFourier_expansion hp g (A.erase x),
    ← Finset.sum_sub_distrib, Finset.mul_sum, pBiasedDeriv_def,
    ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := ({x} ⊆ ·))]
  have hZero : (∑ T ∈ Finset.univ.filter (fun T ↦ ¬ ({x} ⊆ T)),
      σ * (pBiasedFourierCoeff p g T * pBiasedBasis p T (insert x A) -
        pBiasedFourierCoeff p g T * pBiasedBasis p T (A.erase x))) = 0 := by
    refine Finset.sum_eq_zero fun T hT ↦ ?_
    have hxT : x ∉ T := by simpa using (Finset.mem_filter.mp hT).2
    have hEq : pBiasedBasis p T (insert x A) = pBiasedBasis p T (A.erase x) :=
      pBiasedBasis_congr_inter fun y hy ↦ by
        have hyx : y ≠ x := fun h ↦ hxT (h ▸ hy)
        simp [hyx]
    rw [hEq, sub_self, mul_zero]
  rw [hZero, add_zero]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hxT : x ∈ T := by simpa using (Finset.mem_filter.mp hT).2
  have hTsplit : T = insert x (T \ {x}) := by
    ext y; by_cases hy : y = x <;> simp [hy, hxT]
  have hxNot : x ∉ T \ {x} := by simp
  have hB1 : pBiasedBasis p T (insert x A) =
      ((1 - p) / σ) * pBiasedBasis p (T \ {x}) A := by
    conv_lhs => rw [hTsplit]
    rw [pBiasedBasis_insert hxNot, pBiasedChar_of_mem (Finset.mem_insert_self x A)]
    congr 1
    exact pBiasedBasis_congr_inter fun y hy ↦ by
      have hyx : y ≠ x := by simpa using (Finset.mem_sdiff.mp hy).2
      simp [hyx]
  have hB2 : pBiasedBasis p T (A.erase x) =
      (-p / σ) * pBiasedBasis p (T \ {x}) A := by
    conv_lhs => rw [hTsplit]
    rw [pBiasedBasis_insert hxNot, pBiasedChar_of_notMem (Finset.notMem_erase x A)]
    congr 1
    exact pBiasedBasis_congr_inter fun y hy ↦ by
      have hyx : y ≠ x := by simpa using (Finset.mem_sdiff.mp hy).2
      simp [hyx]
  rw [hB1, hB2]
  field_simp [hσNe]; ring

lemma pBiasedDeriv_insert {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {x : X} {S : Finset X} (hx : x ∉ S) (g : Finset X → ℝ) (A : Finset X) :
    pBiasedDeriv p (insert x S) g A = pBiasedDeriv p {x} (pBiasedDeriv p S g) A := by
  rw [pBiasedDeriv_def, pBiasedDeriv_def]
  have hRewrite :
      (∑ T ∈ Finset.univ.filter ({x} ⊆ ·),
        pBiasedFourierCoeff p (pBiasedDeriv p S g) T * pBiasedBasis p (T \ {x}) A) =
      ∑ T ∈ Finset.univ.filter (fun T ↦ {x} ⊆ T ∧ Disjoint T S),
        pBiasedFourierCoeff p g (T ∪ S) * pBiasedBasis p (T \ {x}) A := by
    simp only [pBiasedFourierCoeff_pBiasedDeriv hp S g]
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases h1 : {x} ⊆ T <;> by_cases h2 : Disjoint T S <;> simp [h1, h2]
  rw [hRewrite]
  refine Finset.sum_nbij (fun T ↦ T \ S) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.singleton_subset_iff, Finset.insert_subset_iff] at hT ⊢
    exact ⟨Finset.mem_sdiff.mpr ⟨hT.1, hx⟩, Finset.sdiff_disjoint⟩
  · intro T₁ hT₁ T₂ hT₂ hEq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.insert_subset_iff] at hT₁ hT₂
    dsimp only at hEq
    rw [← Finset.sdiff_union_of_subset hT₁.2, ← Finset.sdiff_union_of_subset hT₂.2, hEq]
  · intro U hU
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.singleton_subset_iff] at hU
    refine ⟨U ∪ S, ?_, Finset.union_sdiff_cancel_right hU.2⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.insert_subset_iff]
    exact ⟨Finset.mem_union_left S hU.1, Finset.subset_union_right⟩
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.insert_subset_iff] at hT
    rw [Finset.sdiff_union_of_subset hT.2]
    congr 2
    ext y; by_cases hy : y = x <;> simp [hy]

/-- **Combinatorial formula for higher-order $p$-biased derivatives**:
$D_S g(A) = \sigma^{|S|} \sum_{R \subseteq S} (-1)^{|S \setminus R|}\, g((A \setminus S) \cup R)$.
-/
theorem pBiasedDeriv_eq_combinatorial {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (S : Finset X) (g : Finset X → ℝ) (A : Finset X) :
    pBiasedDeriv p S g A =
      (Real.sqrt (p * (1 - p))) ^ S.card *
        ∑ R ∈ S.powerset, (-1 : ℝ) ^ (S \ R).card * g ((A \ S) ∪ R) := by
  induction S using Finset.induction_on generalizing A with
  | empty => simp [pBiasedDeriv_empty hp]
  | @insert x S hxS ih =>
    rw [pBiasedDeriv_insert hp hxS, pBiasedDeriv_singleton hp, ih (insert x A), ih (A.erase x),
      Finset.card_insert_of_notMem hxS, pow_succ', mul_assoc, ← mul_sub]
    congr 1
    congr 1
    rw [sum_powerset_insert hxS, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun R hR ↦ ?_
      have hxR : x ∉ R := fun h ↦ hxS (Finset.mem_powerset.mp hR h)
      have hSdiff : insert x S \ insert x R = S \ R := by
        ext y; by_cases hy : y = x <;> simp [hy, hxS, hxR]
      have hSet : (A \ insert x S) ∪ insert x R = (insert x A \ S) ∪ R := by
        ext y; by_cases hy : y = x <;> simp [hy, hxS, hxR]
      rw [hSdiff, hSet]
    · refine Finset.sum_congr rfl fun R hR ↦ ?_
      have hxR : x ∉ R := fun h ↦ hxS (Finset.mem_powerset.mp hR h)
      have hSdiff : insert x S \ R = insert x (S \ R) := by
        ext y; by_cases hy : y = x <;> simp [hy, hxR]
      have hxNotDiff : x ∉ S \ R := fun h ↦ hxS (Finset.mem_sdiff.mp h).1
      have hSet : (A \ insert x S) ∪ R = (A.erase x \ S) ∪ R := by
        ext y; by_cases hy : y = x <;> simp [hy]
      rw [hSdiff, Finset.card_insert_of_notMem hxNotDiff, pow_succ', hSet]; ring

end PBiasedFourier

end BooleanFunction.GlobalHypercontractivity
