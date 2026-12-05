module

public import PaperLib.AlgebraicGeometry.SurfaceSingularity.TopologicalSpectrum

/-!
# Combinatorial Poincaré Series of Rational Resolution Graphs

Pure (standard Lean axioms) combinatorics of the signed binomial series, multivariable
Poincaré series coefficients, rational homology sphere descent, and Laufer–Lipman Euler
inequalities on rational resolution graphs:

* Signed binomial coefficients `AlgebraicGeometry.negOnePowChoose` together with iterated
  simplex-sum identities (`sum_range_negOnePowChoose`, `sum_pi_filter_negOnePowChoose`).
* Graph valency and multivariable Poincaré coefficients `ResolutionGraph.valency`,
  `ResolutionGraph.topologicalPoincareCoeff`, and `ResolutionGraph.integralPoincareCoeff`.
* Acyclicity and rational homology sphere descent (`cycleEuler_restrict`,
  `IsRational.restrict`, `isRationalHomologySphere_of_isRational`) together with Laufer
  computation-sequence Euler inequalities (`cycleEuler_lipmanClosure_le`,
  `cycleEuler_lipmanClosure_add_basisCycle`).

## Main declarations

* `AlgebraicGeometry.negOnePowChoose`, `AlgebraicGeometry.sum_range_negOnePowChoose`,
  `AlgebraicGeometry.sum_pi_filter_negOnePowChoose`.
* `AlgebraicGeometry.ResolutionGraph.valency`,
  `AlgebraicGeometry.ResolutionGraph.topologicalPoincareCoeff`,
  `AlgebraicGeometry.ResolutionGraph.integralPoincareCoeff`.
* `AlgebraicGeometry.ResolutionGraph.cycleEuler_restrict`,
  `AlgebraicGeometry.ResolutionGraph.IsRational.restrict`,
  `AlgebraicGeometry.ResolutionGraph.isRationalHomologySphere_of_isRational`,
  `AlgebraicGeometry.ResolutionGraph.cycleEuler_lipmanClosure_le`,
  `AlgebraicGeometry.ResolutionGraph.cycleEuler_lipmanClosure_add_basisCycle`.
-/

@[expose] public section

namespace AlgebraicGeometry

section SignedBinomial

/-- Signed generalized binomial coefficient `(-1)^a * C(d, a)`, giving the coefficient of `u^a`
in the formal power series expansion of `(1 - u)^d` at `u = 0` for every `d : ℤ` and `a : ℕ`. -/
def negOnePowChoose (d : ℤ) (a : ℕ) : ℤ :=
  if 0 ≤ d then (-1 : ℤ) ^ a * (Nat.choose d.toNat a : ℤ)
  else (Nat.choose ((-d).toNat + a - 1) a : ℤ)

theorem negOnePowChoose_def (d : ℤ) (a : ℕ) :
    negOnePowChoose d a =
      if 0 ≤ d then (-1 : ℤ) ^ a * (Nat.choose d.toNat a : ℤ)
      else (Nat.choose ((-d).toNat + a - 1) a : ℤ) := rfl

@[simp] theorem negOnePowChoose_zero_right (d : ℤ) : negOnePowChoose d 0 = 1 := by
  rw [negOnePowChoose_def]; split_ifs <;> simp

@[simp] theorem negOnePowChoose_neg_one (a : ℕ) : negOnePowChoose (-1) a = 1 := by
  rw [negOnePowChoose_def]; simp

@[simp] theorem negOnePowChoose_neg_two (a : ℕ) : negOnePowChoose (-2) a = (a : ℤ) + 1 := by
  rw [negOnePowChoose_def, ite_eq_right (by omega : ¬ (0 : ℤ) ≤ -2)]
  have hsub : (-(-2 : ℤ)).toNat + a - 1 = a + 1 := by omega
  rw [hsub, Nat.choose_succ_self_right]; push_cast; ring

@[simp] theorem negOnePowChoose_zero_left (a : ℕ) :
    negOnePowChoose 0 a = if a = 0 then 1 else 0 := by
  rw [negOnePowChoose_def]; cases a <;> simp

@[simp] theorem negOnePowChoose_one_left (a : ℕ) :
    negOnePowChoose 1 a = if a = 0 then 1 else if a = 1 then -1 else 0 := by
  rw [negOnePowChoose_def]; rcases a with _ | _ | a <;> simp [Nat.choose_eq_zero_of_lt]

end SignedBinomial

namespace ResolutionGraph

section GraphPoincare

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vertex **valency** `κ_i = ∑_{j ≠ i} (E_i · E_j)` of a curve `i` in `G`. -/
def valency (G : ResolutionGraph ι) (i : ι) : ℕ :=
  ∑ j ∈ Finset.univ.erase i, (G.interMatrix i j).toNat

theorem valency_def (G : ResolutionGraph ι) (i : ι) :
    G.valency i = ∑ j ∈ Finset.univ.erase i, (G.interMatrix i j).toNat := rfl

/-- When distinct components meet in at most one point, `G.valency i` equals the number of
neighbors of `i` in `G.dualGraph`. -/
theorem valency_eq_card_adj (G : ResolutionGraph ι) (i : ι)
    (hsimple : ∀ j : ι, i ≠ j → G.interMatrix i j ≤ 1) :
    G.valency i = (Finset.univ.filter (fun j ↦ i ≠ j ∧ 0 < G.interMatrix i j)).card := by
  rw [valency_def, Finset.card_filter,
    ← Finset.sum_erase_add Finset.univ (fun j ↦ if i ≠ j ∧ 0 < G.interMatrix i j then 1 else 0)
      (Finset.mem_univ i)]
  simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
  have hnn := G.interMatrix_offDiag_nonneg i j hij; have hle := hsimple j hij
  by_cases hpos : 0 < G.interMatrix i j
  · simp [hij, (by omega : G.interMatrix i j = 1)]
  · simp [hij, (by omega : G.interMatrix i j = 0)]

/-- Coefficient `\mathfrak{p}(l')` of `\mathbf{t}^{l'}` in the topological multivariable Poincaré
series `Z(\mathbf{t}) = \prod_{i \in \iota} (1 - \mathbf{t}^{E_i^*})^{\kappa_i - 2}`. -/
noncomputable def topologicalPoincareCoeff (G : ResolutionGraph ι) (l' : ι → ℚ) : ℤ := by
  classical
  exact if l' ∈ G.dualLipmanCone then
    ∏ i : ι, negOnePowChoose ((G.valency i : ℤ) - 2)
      ((-⌊G.interQ l' (ofCycle (basisCycle i))⌋).toNat)
  else 0

theorem topologicalPoincareCoeff_of_mem_dualLipmanCone (G : ResolutionGraph ι) {l' : ι → ℚ}
    (hl' : l' ∈ G.dualLipmanCone) :
    G.topologicalPoincareCoeff l' =
      ∏ i : ι, negOnePowChoose ((G.valency i : ℤ) - 2)
        ((-⌊G.interQ l' (ofCycle (basisCycle i))⌋).toNat) := by
  classical simp [topologicalPoincareCoeff, hl']

theorem topologicalPoincareCoeff_of_notMem_dualLipmanCone (G : ResolutionGraph ι) {l' : ι → ℚ}
    (hl' : l' ∉ G.dualLipmanCone) : G.topologicalPoincareCoeff l' = 0 := by
  classical simp [topologicalPoincareCoeff, hl']

/-- Coefficient `\mathfrak{p}(l)` of `\mathbf{t}^l` in the integral part `Z_0(\mathbf{t})` of
the topological multivariable Poincaré series. -/
noncomputable def integralPoincareCoeff (G : ResolutionGraph ι) (l : ExceptionalCycle ι) : ℤ :=
  G.topologicalPoincareCoeff (ofCycle l)

theorem integralPoincareCoeff_def (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    G.integralPoincareCoeff l = G.topologicalPoincareCoeff (ofCycle l) := rfl

theorem integralPoincareCoeff_of_mem_lipmanCone (G : ResolutionGraph ι) {l : ExceptionalCycle ι}
    (hl : l ∈ G.lipmanCone) :
    G.integralPoincareCoeff l =
      ∏ i : ι, negOnePowChoose ((G.valency i : ℤ) - 2) ((-G.inter l (basisCycle i)).toNat) := by
  rw [integralPoincareCoeff_def,
    G.topologicalPoincareCoeff_of_mem_dualLipmanCone (G.ofCycle_mem_dualLipmanCone_iff.mpr hl)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [G.interQ_ofCycle, Int.floor_intCast]

theorem integralPoincareCoeff_of_notMem_lipmanCone (G : ResolutionGraph ι)
    {l : ExceptionalCycle ι} (hl : l ∉ G.lipmanCone) : G.integralPoincareCoeff l = 0 :=
  G.topologicalPoincareCoeff_of_notMem_dualLipmanCone (mt G.ofCycle_mem_dualLipmanCone_iff.mp hl)

end GraphPoincare

end ResolutionGraph

end AlgebraicGeometry

end

public section

namespace AlgebraicGeometry

section SignedBinomialSums

private lemma negOnePowChoose_pascal (r : ℤ) (M : ℕ) :
    negOnePowChoose (r - 1) M + negOnePowChoose r (M + 1) =
      negOnePowChoose (r - 1) (M + 1) := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = -((k : ℤ) + 1) :=
      ⟨(-r - 1).toNat, by omega⟩
    rw [hk]
    have h1 : ((-( (k : ℤ) + 1) : ℤ) - 1) < 0 := by omega
    have h2 : (-((k : ℤ) + 1)) < 0 := by omega
    rw [negOnePowChoose_def, ite_eq_right (not_le.mpr h1),
      negOnePowChoose_def, ite_eq_right (not_le.mpr h2),
      negOnePowChoose_def, ite_eq_right (not_le.mpr h1)]
    have ha : (-((-( (k : ℤ) + 1) : ℤ) - 1)).toNat + M - 1 = k + M + 1 := by omega
    have hb : (-(-((k : ℤ) + 1))).toNat + (M + 1) - 1 = k + M + 1 := by omega
    have hc : (-((-( (k : ℤ) + 1) : ℤ) - 1)).toNat + (M + 1) - 1 = k + M + 2 := by omega
    rw [ha, hb, hc, Nat.choose_succ_succ (k + M + 1) M]
    push_cast; ring
  · simp
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, r = (k : ℤ) + 1 := ⟨(r - 1).toNat, by omega⟩
    rw [hk]
    have h1 : (0 : ℤ) ≤ ((k : ℤ) + 1) - 1 := by omega
    have h2 : (0 : ℤ) ≤ (k : ℤ) + 1 := by omega
    simp only [negOnePowChoose_def, h1, h2, ↓reduceIte]
    have ha : (((k : ℤ) + 1) - 1).toNat = k := by omega
    have hb : ((k : ℤ) + 1).toNat = k + 1 := by omega
    rw [ha, hb, Nat.choose_succ_succ k M, pow_succ]
    push_cast; ring

/-- Summation identity `∑_{b=0}^M (-1)^{M - b} C(r, M - b) = (-1)^M C(r - 1, M)`. -/
theorem sum_range_negOnePowChoose (r : ℤ) (M : ℕ) :
    ∑ b ∈ Finset.range (M + 1), negOnePowChoose r (M - b) = negOnePowChoose (r - 1) M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    rw [ih, negOnePowChoose_pascal]

/-- Multivariable simplex binomial identity: summing `negOnePowChoose r (M - ∑_{w ∈ T} b w)`
over tuples `b` supported on `T` with `∑_{w ∈ T} b w ≤ M` gives
`negOnePowChoose (r - T.card) M`. -/
theorem sum_pi_filter_negOnePowChoose {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset α) (r : ℤ) (M : ℕ) :
    ∑ b ∈ (Fintype.piFinset fun w : α ↦ if w ∈ T then Finset.range (M + 1) else {0}).filter
        (fun b ↦ ∑ w ∈ T, b w ≤ M),
      negOnePowChoose r (M - ∑ w ∈ T, b w) =
      negOnePowChoose (r - (T.card : ℤ)) M := by
  induction T using Finset.induction_on generalizing M with
  | empty =>
    have hpi :
        ((Fintype.piFinset fun _ : α ↦ ({0} : Finset ℕ)).filter
          fun b ↦ ∑ w ∈ (∅ : Finset α), b w ≤ M) = {0} := by
      ext b; simp [funext_iff]
    simp only [Finset.notMem_empty, ↓reduceIte]
    rw [hpi]; simp
  | @insert x T hx ih =>
    let B_all :=
      (Fintype.piFinset fun w : α ↦
        if w ∈ insert x T then Finset.range (M + 1) else {0}).filter
        (fun b ↦ ∑ w ∈ insert x T, b w ≤ M)
    let B_t (t : ℕ) :=
      (Fintype.piFinset fun w : α ↦
        if w ∈ T then Finset.range (M - t + 1) else {0}).filter
        (fun b' ↦ ∑ w ∈ T, b' w ≤ M - t)
    have hmaps : ∀ b ∈ B_all, b x ∈ Finset.range (M + 1) := fun b hb ↦ by
      have hmem := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hb).1 x
      simpa [Finset.mem_insert_self] using hmem
    rw [← Finset.sum_fiberwise_of_maps_to (s := B_all) (t := Finset.range (M + 1))
      (g := fun b ↦ b x) hmaps]
    have hfiber : ∀ t ∈ Finset.range (M + 1),
        (∑ b ∈ B_all.filter (fun b ↦ b x = t),
          negOnePowChoose r (M - ∑ w ∈ insert x T, b w)) =
          ∑ b' ∈ B_t t, negOnePowChoose r ((M - t) - ∑ w ∈ T, b' w) := by
      intro t ht
      have ht_le : t ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      refine Finset.sum_bij (fun b _ ↦ Function.update b x 0) ?_ ?_ ?_ ?_
      · intro b hb
        have hb' := Finset.mem_filter.mp hb
        have hbx : b x = t := hb'.2
        have hball := Finset.mem_filter.mp hb'.1
        have hsum : ∑ w ∈ T, Function.update b x 0 w ≤ M - t := by
          have h1 : ∑ w ∈ insert x T, b w = t + ∑ w ∈ T, b w := by
            rw [Finset.sum_insert hx, hbx]
          have h2 : ∑ w ∈ T, Function.update b x 0 w = ∑ w ∈ T, b w :=
            Finset.sum_congr rfl fun w hw ↦ by
              have hne : w ≠ x := fun heq ↦ hx (heq ▸ hw)
              exact Function.update_of_ne hne _ _
          omega
        refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun w ↦ ?_, hsum⟩
        by_cases hwT : w ∈ T
        · have hwx : w ≠ x := fun heq ↦ hx (heq ▸ hwT)
          have hle : Function.update b x 0 w ≤ M - t :=
            (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hwT).trans hsum
          simpa [hwT] using Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        · by_cases hwx : w = x
          · subst hwx; simp [hwT]
          · have hmem := Fintype.mem_piFinset.mp hball.1 w
            simp only [Finset.mem_insert, hwT, hwx, or_self, ↓reduceIte,
              Finset.mem_singleton] at hmem ⊢
            simpa [Function.update_of_ne hwx] using hmem
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 := (Finset.mem_filter.mp hb₁).2
        have h2 := (Finset.mem_filter.mp hb₂).2
        ext w; by_cases hwx : w = x
        · subst hwx; rw [h1, h2]
        · have hcon := congrFun heq w
          simpa [Function.update_of_ne hwx] using hcon
      · intro b' hb'
        have hb'' := Finset.mem_filter.mp hb'
        refine ⟨Function.update b' x t, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Fintype.mem_piFinset.mpr fun w ↦ ?_, ?_⟩, by simp⟩, ?_⟩
        · by_cases hwx : w = x
          · subst hwx; simpa [Finset.mem_insert_self] using ht
          · have hmem := Fintype.mem_piFinset.mp hb''.1 w
            by_cases hwT : w ∈ T
            · simp only [Finset.mem_insert, hwT, or_true, ↓reduceIte, Finset.mem_range]
              simp only [hwT, ↓reduceIte, Finset.mem_range] at hmem
              rw [Function.update_of_ne hwx]; omega
            · simp only [Finset.mem_insert, hwx, hwT, or_self, ↓reduceIte,
                Finset.mem_singleton] at hmem ⊢
              rw [Function.update_of_ne hwx]; exact hmem
        · rw [Finset.sum_insert hx, Function.update_self]
          have hsumT : ∑ w ∈ T, Function.update b' x t w = ∑ w ∈ T, b' w :=
            Finset.sum_congr rfl fun w hw ↦ by
              have hne : w ≠ x := fun heq ↦ hx (heq ▸ hw)
              exact Function.update_of_ne hne _ _
          rw [hsumT]; have := hb''.2; omega
        · ext w; by_cases hwx : w = x
          · subst hwx
            have hmem : b' w ∈ if w ∈ T then Finset.range (M - t + 1) else ({0} : Finset ℕ) :=
              Fintype.mem_piFinset.mp hb''.1 w
            simp only [hx, ↓reduceIte, Finset.mem_singleton] at hmem
            simp [hmem]
          · simp [Function.update_of_ne hwx]
      · intro b hb
        have hb' := Finset.mem_filter.mp hb
        have hsum : ∑ w ∈ insert x T, b w = t + ∑ w ∈ T, Function.update b x 0 w := by
          rw [Finset.sum_insert hx, hb'.2]
          congr 1; exact Finset.sum_congr rfl fun w hw ↦ by
            have hne : w ≠ x := fun heq ↦ hx (heq ▸ hw)
            exact (Function.update_of_ne hne _ _).symm
        rw [hsum, Nat.sub_add_eq]
    rw [Finset.sum_congr rfl hfiber]
    have hih : ∀ t ∈ Finset.range (M + 1),
        (∑ b' ∈ B_t t, negOnePowChoose r ((M - t) - ∑ w ∈ T, b' w)) =
          negOnePowChoose (r - (T.card : ℤ)) (M - t) := fun t _ ↦ ih (M - t)
    rw [Finset.sum_congr rfl hih, sum_range_negOnePowChoose, Finset.card_insert_of_notMem hx]
    push_cast; ring_nf

end SignedBinomialSums

namespace ResolutionGraph

section RationalGraphDescent

private lemma sum_dite_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (f : ↥B → ℤ) :
    (∑ i : ι, if h : i ∈ B then f ⟨i, h⟩ else 0) = ∑ x : ↥B, f x := by
  have h1 : (∑ i : ι, if h : i ∈ B then f ⟨i, h⟩ else 0) =
      ∑ i ∈ B, if h : i ∈ B then f ⟨i, h⟩ else 0 :=
    (Finset.sum_subset (Finset.subset_univ B) fun i _ hi ↦ by simp [hi]).symm
  rw [h1, ← Finset.sum_coe_sort B fun i ↦ if h : i ∈ B then f ⟨i, h⟩ else 0]
  exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]

private lemma restrict_inter_eq_inter_extend {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (B : Finset ι) (C D : ↥B → ℤ) :
    (G.restrict B).inter C D =
      G.inter (fun i ↦ if h : i ∈ B then C ⟨i, h⟩ else 0)
        (fun i ↦ if h : i ∈ B then D ⟨i, h⟩ else 0) := by
  simp only [inter_def, restrict_interMatrix]
  symm
  calc
    (∑ i : ι, ∑ j : ι, (if h : i ∈ B then C ⟨i, h⟩ else 0) * G.interMatrix i j *
        (if h : j ∈ B then D ⟨j, h⟩ else 0))
      = ∑ i : ι, if hi : i ∈ B then ∑ j : ι, if hj : j ∈ B then
          C ⟨i, hi⟩ * G.interMatrix i j * D ⟨j, hj⟩ else 0 else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ B
        · simp only [hi, ↓reduceDIte]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hj : j ∈ B <;> simp [hj]
        · simp [hi]
    _ = ∑ x : ↥B, ∑ y : ↥B, C x * G.interMatrix x.1 y.1 * D y := by
        rw [sum_dite_mem B fun x ↦ ∑ j : ι, if hj : j ∈ B then
          C x * G.interMatrix x.1 j * D ⟨j, hj⟩ else 0]
        refine Finset.sum_congr rfl fun x _ ↦
          sum_dite_mem B fun y ↦ C x * G.interMatrix x.1 y.1 * D y

private lemma restrict_canonicalInter_eq_canonicalInter_extend {ι : Type*} [Fintype ι]
    [DecidableEq ι] (G : ResolutionGraph ι) (B : Finset ι) (D : ↥B → ℤ) :
    (G.restrict B).canonicalInter D =
      G.canonicalInter (fun i ↦ if h : i ∈ B then D ⟨i, h⟩ else 0) := by
  simp only [canonicalInter_def, restrict_interMatrix, restrict_genus]
  symm
  calc
    (∑ i : ι, (if h : i ∈ B then D ⟨i, h⟩ else 0) *
        (-G.interMatrix i i + 2 * (G.genus i : ℤ) - 2))
      = ∑ i : ι, if h : i ∈ B then D ⟨i, h⟩ * (-G.interMatrix i i + 2 * (G.genus i : ℤ) - 2)
          else 0 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ B <;> simp [hi]
    _ = ∑ x : ↥B, D x * (-G.interMatrix x.1 x.1 + 2 * (G.genus x.1 : ℤ) - 2) :=
        sum_dite_mem B fun x ↦ D x * (-G.interMatrix x.1 x.1 + 2 * (G.genus x.1 : ℤ) - 2)

/-- Arithmetic cycle Euler characteristic of a restricted cycle equals the Euler characteristic of
its zero extension on the ambient graph. -/
theorem cycleEuler_restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (B : Finset ι) (D : ExceptionalCycle ↥B) :
    (G.restrict B).cycleEuler D =
      G.cycleEuler (fun i ↦ if h : i ∈ B then D ⟨i, h⟩ else 0) := by
  have htwo : 2 * (G.restrict B).cycleEuler D =
      2 * G.cycleEuler (fun i ↦ if h : i ∈ B then D ⟨i, h⟩ else 0) := by
    rw [two_mul_cycleEuler, two_mul_cycleEuler,
      restrict_inter_eq_inter_extend, restrict_canonicalInter_eq_canonicalInter_extend]
  omega

/-- Every principal restriction `G.restrict B` of a rational resolution graph is rational. -/
theorem IsRational.restrict {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ResolutionGraph ι} (hrat : G.IsRational) (B : Finset ι) :
    (G.restrict B).IsRational := by
  rw [isRational_iff]
  intro D hD
  let D_ext : ExceptionalCycle ι := fun i ↦ if h : i ∈ B then D ⟨i, h⟩ else 0
  have hD_nn : ∀ i : ι, 0 ≤ D_ext i := fun i ↦ by
    dsimp only [D_ext]; split_ifs with h
    · exact hD.1 ⟨i, h⟩
    · exact le_rfl
  obtain ⟨b, hb⟩ : ∃ b : ↥B, 0 < D b := by
    by_contra hnone; push Not at hnone
    exact hD.ne (funext fun x ↦
      le_antisymm (show (0 : ℤ) ≤ D x from hD.1 x) (show D x ≤ (0 : ℤ) from hnone x))
  have hD_pos : 0 < D_ext := ⟨hD_nn, fun hle ↦ by
    have h0 : D_ext b.1 ≤ 0 := hle b.1
    simp only [D_ext, b.2, ↓reduceDIte, Subtype.coe_eta] at h0
    omega⟩
  rw [G.cycleEuler_restrict B D]
  exact hrat D_ext hD_pos

private lemma two_mul_length_le_card_adj_of_isTrail {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {B : Finset V} :
    ∀ {a b : V} (p : G.Walk a b), p.IsTrail → (∀ x ∈ p.support, x ∈ B) →
      2 * p.length ≤
        ((B ×ˢ B).filter
          (fun xy : V × V ↦ G.Adj xy.1 xy.2 ∧ s(xy.1, xy.2) ∈ p.edges)).card
  | _, _, .nil, _, _ => by simp
  | a, b, .cons (v := c) hadj q, htrail, hsupp => by
    have hq_trail : q.IsTrail := htrail.of_cons
    have hq_supp : ∀ x ∈ q.support, x ∈ B := fun x hx ↦
      hsupp x (by simp [SimpleGraph.Walk.support_cons, hx])
    have ih := two_mul_length_le_card_adj_of_isTrail q hq_trail hq_supp
    have hnot : s(a, c) ∉ q.edges := by
      have hnd := htrail.edges_nodup
      rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
      exact hnd.1
    have haB : a ∈ B := hsupp a (by simp)
    have hcB : c ∈ B := hsupp c (by simp)
    let E_cons := (B ×ˢ B).filter
      (fun xy : V × V ↦ G.Adj xy.1 xy.2 ∧ s(xy.1, xy.2) ∈ (SimpleGraph.Walk.cons hadj q).edges)
    let E_q := (B ×ˢ B).filter
      (fun xy : V × V ↦ G.Adj xy.1 xy.2 ∧ s(xy.1, xy.2) ∈ q.edges)
    have hac_mem : (a, c) ∈ E_cons := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨haB, hcB⟩, hadj, by simp⟩
    have hca_mem : (c, a) ∈ E_cons := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hcB, haB⟩, hadj.symm, by simp [Sym2.eq_swap]⟩
    have hac_not : (a, c) ∉ E_q := fun h ↦ hnot (Finset.mem_filter.mp h).2.2
    have hca_not : (c, a) ∉ E_q := fun h ↦ hnot (by
      simpa [Sym2.eq_swap] using (Finset.mem_filter.mp h).2.2)
    have hne : (a, c) ≠ (c, a) := fun h ↦ hadj.ne (Prod.mk.inj h).1
    have hsub : insert (a, c) (insert (c, a) E_q) ⊆ E_cons := by
      intro xy hxy
      rcases Finset.mem_insert.mp hxy with rfl | hxy
      · exact hac_mem
      · rcases Finset.mem_insert.mp hxy with rfl | hxy
        · exact hca_mem
        · have hf := Finset.mem_filter.mp hxy
          exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1, by simp [hf.2.2]⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hne, hac_not]),
      Finset.card_insert_of_notMem hca_not] at hcard
    change 2 * q.length ≤ E_q.card at ih
    change 2 * (q.length + 1) ≤ E_cons.card
    omega

/-- Every rational resolution graph has genus-0 vertices, simple intersections `E_i · E_j ≤ 1`
(`i ≠ j`), and an acyclic dual graph, so it is a rational homology sphere graph. -/
theorem isRationalHomologySphere_of_isRational {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (hrat : G.IsRational) : G.IsRationalHomologySphere := by
  classical
  have hgen : ∀ i : ι, G.genus i = 0 := fun i ↦ by
    have h1 := hrat (basisCycle i) (basisCycle_pos i)
    rw [G.cycleEuler_basisCycle i] at h1
    omega
  have hsimple : ∀ i j : ι, i ≠ j → G.interMatrix i j ≤ 1 := fun i j hij ↦ by
    have hpos : 0 < basisCycle i + basisCycle j :=
      lt_of_lt_of_le (basisCycle_pos i) (le_add_of_nonneg_right (basisCycle_nonneg j))
    have h1 := hrat (basisCycle i + basisCycle j) hpos
    rw [G.cycleEuler_add_basisCycle, G.cycleEuler_basisCycle, hgen i, hgen j,
      G.inter_basisCycle_basisCycle] at h1
    omega
  refine ⟨hgen, hsimple, fun v c hc ↦ ?_⟩
  let B : Finset ι := c.support.toFinset
  have hvB : v ∈ B := List.mem_toFinset.mpr c.start_mem_support
  have hBpos : 0 < reducedCycle B := ⟨reducedCycle_nonneg B, fun hle ↦ by
    have := hle v
    simp only [reducedCycle_apply, hvB, ↓reduceIte, Pi.zero_apply] at this
    omega⟩
  have hratB := hrat (reducedCycle B) hBpos
  rw [G.cycleEuler_reducedCycle B] at hratB
  have hgenB : ∑ x ∈ B, (G.genus x : ℤ) = 0 := Finset.sum_eq_zero fun x _ ↦ by simp [hgen x]
  have hcardB : B.card ≤ c.length := by
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | cons hadj q =>
      have hvq : v ∈ q.support := by
        simp [q.end_mem_support]
      have heq : (SimpleGraph.Walk.cons hadj q).support.toFinset = q.support.toFinset := by
        ext x; simp [SimpleGraph.Walk.support_cons, hvq]
      dsimp only [B]; rw [heq, SimpleGraph.Walk.length_cons]
      exact (List.toFinset_card_le q.support).trans_eq q.length_support
  have htrail := two_mul_length_le_card_adj_of_isTrail (B := B) c hc.isTrail
    (fun x hx ↦ List.mem_toFinset.mpr hx)
  have hsub :
      (B ×ˢ B).filter (fun xy : ι × ι ↦ G.dualGraph.Adj xy.1 xy.2 ∧ s(xy.1, xy.2) ∈ c.edges) ⊆
        (B ×ˢ B).filter (fun xy : ι × ι ↦ G.dualGraph.Adj xy.1 xy.2) := fun _ hxy ↦
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxy).1, (Finset.mem_filter.mp hxy).2.1⟩
  have hsum_adj :
      ((B ×ˢ B).filter (fun xy : ι × ι ↦ G.dualGraph.Adj xy.1 xy.2)).card ≤
        ∑ v ∈ B, ∑ u ∈ B, if u = v then (0 : ℤ) else G.interMatrix u v := by
    have hnat : ((B ×ˢ B).filter (fun xy : ι × ι ↦ G.dualGraph.Adj xy.1 xy.2)).card =
        ∑ x ∈ B, ∑ y ∈ B, if G.dualGraph.Adj x y then 1 else 0 := by
      rw [Finset.card_filter, Finset.sum_product]
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Nat.cast_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hxy : y = x
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte, ← G.interMatrix_isSymm.apply y x]
      by_cases hadj : G.dualGraph.Adj x y
      · simp only [hadj, ↓reduceIte, Nat.cast_one]; exact hadj.2
      · simp only [hadj, ↓reduceIte, Nat.cast_zero]
        exact G.interMatrix_offDiag_nonneg x y (Ne.symm hxy)
  have hcard_le : ((B ×ˢ B).filter
        (fun xy : ι × ι ↦ G.dualGraph.Adj xy.1 xy.2 ∧ s(xy.1, xy.2) ∈ c.edges)).card ≤
      ((B ×ˢ B).filter (fun xy : ι × ι ↦ G.dualGraph.Adj xy.1 xy.2)).card :=
    Finset.card_le_card hsub
  have htwo := G.two_mul_edgeWeightSum B
  omega

/-- The Lipman closure does not increase the arithmetic cycle Euler characteristic:
`χ(lipmanClosure D) ≤ χ(D)` for every resolution graph `G` and cycle `D`. -/
theorem cycleEuler_lipmanClosure_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (D : ExceptionalCycle ι) :
    G.cycleEuler (G.lipmanClosure D) ≤ G.cycleEuler D := by
  suffices h : ∀ (n : ℕ) (D : ExceptionalCycle ι),
      ∑ i : ι, (G.lipmanClosure D i - D i).toNat ≤ n →
        G.cycleEuler (G.lipmanClosure D) ≤ G.cycleEuler D from
    h _ D le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro D hn
    by_cases hmem : D ∈ G.lipmanCone
    · rw [(G.lipmanClosure_eq_self_iff D).mpr hmem]
    · obtain ⟨i, hi⟩ : ∃ i : ι, 0 < G.inter D (basisCycle i) := by
        by_contra hnone; push Not at hnone
        exact hmem ((G.mem_lipmanCone).mpr hnone)
      let D' : ExceptionalCycle ι := D + basisCycle i
      have hD'_le : D' ≤ G.lipmanClosure D := by
        intro j
        by_cases hji : j = i
        · subst hji
          by_contra hlt
          push Not at hlt
          have hle : D j ≤ G.lipmanClosure D j := G.le_lipmanClosure D j
          have hlt' : G.lipmanClosure D j < D j + 1 := by
            simpa [D', basisCycle_apply] using hlt
          have heq : D j = G.lipmanClosure D j := by omega
          have hmono := G.inter_basisCycle_right_mono_of_eq (G.le_lipmanClosure D) heq
          have hant := (G.mem_lipmanCone.mp (G.lipmanClosure_mem_lipmanCone D)) j
          omega
        · simp only [D', Pi.add_apply, basisCycle_apply, hji, ↓reduceIte, add_zero]
          exact G.le_lipmanClosure D j
      have hcl_eq : G.lipmanClosure D' = G.lipmanClosure D :=
        le_antisymm (G.lipmanClosure_le (G.lipmanClosure_mem_lipmanCone D) hD'_le)
          (G.lipmanClosure_mono (le_add_of_nonneg_right (basisCycle_nonneg i)))
      have hlt_n : ∑ k : ι, (G.lipmanClosure D' k - D' k).toNat < n := by
        refine lt_of_lt_of_le ?_ hn
        rw [hcl_eq]
        refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
        · have hk : D k ≤ D' k := le_add_of_nonneg_right (basisCycle_nonneg i) k
          omega
        · have hi_le : D' i ≤ G.lipmanClosure D i := hD'_le i
          simp only [D', Pi.add_apply, basisCycle_apply, ↓reduceIte] at hi_le ⊢
          omega
      have hstep := ih _ hlt_n D' le_rfl
      rw [hcl_eq] at hstep
      have hce : G.cycleEuler D' =
          G.cycleEuler D + 1 - (G.genus i : ℤ) - G.inter D (basisCycle i) :=
        G.cycleEuler_add_basisCycle D i
      omega

/-- On a rational resolution graph, adding a single basis curve `E_j` to a Lipman-cone cycle `a`
preserves `χ` under Lipman closure: `χ(lipmanClosure (a + E_j)) = χ(a + E_j)`. -/
theorem cycleEuler_lipmanClosure_add_basisCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (hrat : G.IsRational) {a : ExceptionalCycle ι}
    (ha : a ∈ G.lipmanCone) (j : ι) :
    G.cycleEuler (G.lipmanClosure (a + basisCycle j)) = G.cycleEuler (a + basisCycle j) := by
  refine le_antisymm (G.cycleEuler_lipmanClosure_le _) ?_
  let S : ExceptionalCycle ι := G.lipmanClosure (a + basisCycle j)
  let B : ExceptionalCycle ι := S - a
  have hS_ge : a + basisCycle j ≤ S := G.le_lipmanClosure _
  have hB_ge : basisCycle j ≤ B := fun k ↦ by
    have := hS_ge k
    simp only [B, Pi.sub_apply, Pi.add_apply] at this ⊢
    omega
  have hB_pos : 0 < B := lt_of_lt_of_le (basisCycle_pos j) hB_ge
  have hrat_B : 1 ≤ G.cycleEuler B := hrat B hB_pos
  have hB_sub_nn : 0 ≤ B - basisCycle j := sub_nonneg.mpr hB_ge
  have ha_ant : G.IsAntiNef a := (G.mem_lipmanCone_iff_isAntiNef).mp ha
  have hinter_sub : G.inter a (B - basisCycle j) ≤ 0 := ha_ant.inter_nonpos_of_nonneg hB_sub_nn
  have hinter_eq : G.inter a B = G.inter a (basisCycle j) + G.inter a (B - basisCycle j) := by
    conv_lhs => rw [show B = basisCycle j + (B - basisCycle j) by abel, G.inter_add_right]
  have hS_euler : G.cycleEuler S = G.cycleEuler a + G.cycleEuler B - G.inter a B := by
    conv_lhs => rw [show S = a + B by simp [B], G.cycleEuler_add]
  have hgen : G.genus j = 0 := (G.isRationalHomologySphere_of_isRational hrat).1 j
  have hce_step : G.cycleEuler (a + basisCycle j) =
      G.cycleEuler a + 1 - (G.genus j : ℤ) - G.inter a (basisCycle j) :=
    G.cycleEuler_add_basisCycle a j
  change G.cycleEuler (a + basisCycle j) ≤ G.cycleEuler S
  omega

end RationalGraphDescent

end ResolutionGraph

end AlgebraicGeometry
