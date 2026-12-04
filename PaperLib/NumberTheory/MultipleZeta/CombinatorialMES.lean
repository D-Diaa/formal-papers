module

public import PaperLib.NumberTheory.MultipleZeta.BiBracket

/-!
# Combinatorial Bi-Multiple Eisenstein Series Morphisms, Depth-1 Symmetry, and Sharpness

Interface lemmas, depth-$1$ swap symmetry, weight-$2$ Bernoulli stuffle cancellation, and
sharpness counterexamples for Bachmann–Burmester combinatorial bi-multiple Eisenstein series
morphisms (Bachmann–Burmester 2023, *Res. Math. Sci.* 10, Paper No. 15; Burmester 2023) proved
under standard Lean axioms:

- **`IsCombinatorialMESMorphism` projection and bracket-span API**:
  `IsCombinatorialMESMorphism.range_eq`, `IsCombinatorialMESMorphism.depthOne`,
  `IsCombinatorialMESMorphism.swap`, `IsCombinatorialMESMorphism.leading_biBracket`,
  `IsCombinatorialMESMorphism.leading_bracket`, and
  `IsCombinatorialMESMorphism.bracket_span_eq`.
- **Depth-$1$ base cases and sharpness counterexamples**:
  - Depth-$1$ swap symmetry `inv_factorial_smul_cmesDepthOne_symm` for all $a, b \in \mathbb{N}$.
  - Exact weight-$2$ stuffle cancellation
    `cmesDepthOne_one_sq_sub_two : cmesDepthOne 1 0 ^ 2 - cmesDepthOne 2 0 = PowerSeries.C (7 / 24)
    + (2 : ℚ) • biBracket [(1, 0), (1, 0)]`, confirming the necessity of the Bernoulli constant
    term $\mathrm{cmesDepthOneConst}(1, 0) = 1/2$.
  - Sharpness counterexample `bracket_one_sq_ne_stuffle`: omitting the Bernoulli constant terms
    violates stuffle multiplicativity at weight $2$ ($q^1$-coefficient $0 \ne 1$).
  - Non-tautology witness `not_isCombinatorialMESMorphism_counit`: the counit-induced algebra
    homomorphism fails `IsCombinatorialMESMorphism`.

## Main declarations

- `MultipleZeta.IsCombinatorialMESMorphism.range_eq`,
  `MultipleZeta.IsCombinatorialMESMorphism.depthOne`,
  `MultipleZeta.IsCombinatorialMESMorphism.swap`,
  `MultipleZeta.IsCombinatorialMESMorphism.leading_biBracket`,
  `MultipleZeta.IsCombinatorialMESMorphism.leading_bracket`,
  `MultipleZeta.IsCombinatorialMESMorphism.bracket_span_eq`.
- `MultipleZeta.inv_factorial_smul_cmesDepthOne_symm`,
  `MultipleZeta.cmesDepthOne_one_sq_sub_two`, `MultipleZeta.bracket_one_sq_ne_stuffle`,
  `MultipleZeta.not_isCombinatorialMESMorphism_counit`.
-/

@[expose] public section

namespace MultipleZeta

/-! ### Part 1: `IsCombinatorialMESMorphism` Projection and Bracket-Span API -/

section MorphismAPI

open BiStuffleAlgebra

/-- The range of any combinatorial bi-MES morphism $G$ as a $\mathbb{Q}$-submodule of
$\mathbb{Q}\llbracket q\rrbracket$ equals `biBracketSpan`. -/
theorem IsCombinatorialMESMorphism.range_eq {G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ}
    (hG : IsCombinatorialMESMorphism G) : G.range.toSubmodule = biBracketSpan :=
  hG.1

/-- On depth-$1$ bi-words, any combinatorial bi-MES morphism $G$ evaluates to `cmesDepthOne`. -/
theorem IsCombinatorialMESMorphism.depthOne {G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ}
    (hG : IsCombinatorialMESMorphism G) (k : ℕ+) (m : ℕ) :
    G (ofBiWord [(k, m)]) = cmesDepthOne k m :=
  hG.2.1 k m

/-- Generating series of any combinatorial bi-MES morphism $G$ are swap-invariant at every depth
$d \ge 1$. -/
theorem IsCombinatorialMESMorphism.swap {G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ}
    (hG : IsCombinatorialMESMorphism G) (d : ℕ) (hd : 1 ≤ d) (a b : Fin d → ℕ) :
    cmesGenCoeff G d a b = cmesSwapGenCoeff G d a b :=
  hG.2.2.1 d hd a b

/-- On every non-empty bi-word $u$, `G (ofBiWord u)` agrees with `biBracket u` modulo
`biBracketWeightFiltration (biWordWeight u - 1)`. -/
theorem IsCombinatorialMESMorphism.leading_biBracket {G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ}
    (hG : IsCombinatorialMESMorphism G) (u : List (ℕ+ × ℕ)) (hu : u ≠ []) :
    G (ofBiWord u) - biBracket u ∈ biBracketWeightFiltration (biWordWeight u - 1) :=
  hG.2.2.2.1 u hu

/-- On every non-empty positive word $w$, `G (ofBiWord (w.map (·, 0)))` agrees with `bracket w`
modulo `bracketWeightFiltration (posWordWeight w - 1)`. -/
theorem IsCombinatorialMESMorphism.leading_bracket {G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ}
    (hG : IsCombinatorialMESMorphism G) (w : List ℕ+) (hw : w ≠ []) :
    G (ofBiWord (w.map (·, 0))) - bracket w ∈
      bracketWeightFiltration (posWordWeight w - 1) :=
  hG.2.2.2.2 w hw

/-- The $\mathbb{Q}$-linear span of the combinatorial multiple Eisenstein series
$\{G(k_1, \dots, k_d)\}$ under any combinatorial bi-MES morphism $G$ equals `bracketSpan`. -/
theorem IsCombinatorialMESMorphism.bracket_span_eq {G : BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ}
    (hG : IsCombinatorialMESMorphism G) :
    Submodule.span ℚ (Set.range fun w : List ℕ+ ↦ G (ofBiWord (w.map (·, 0)))) =
      bracketSpan :=
  span_range_map_zero_eq_bracketSpan_of_leading hG.leading_bracket

end MorphismAPI

/-! ### Part 2: Depth-1 Swap Symmetry, Bernoulli Stuffle Cancellation, and Sharpness -/

section BaseCasesAndSharpness

open PowerSeries BiStuffleAlgebra

private lemma inv_factorial_mul_cmesDepthOneConst_zero_succ (b : ℕ) :
    ((b + 1).factorial : ℚ)⁻¹ * cmesDepthOneConst (Nat.toPNat' 1) (b + 1) =
      ((0 : ℕ).factorial : ℚ)⁻¹ * cmesDepthOneConst (Nat.toPNat' (b + 1 + 1)) 0 := by
  have hbf : (b.factorial : ℚ) ≠ 0 :=
    (Nat.cast_ne_zero (R := ℚ)).mpr (Nat.factorial_ne_zero b)
  simp only [cmesDepthOneConst_def, show (Nat.toPNat' 1 : ℕ) = 1 from rfl,
    show (Nat.toPNat' (b + 1 + 1) : ℕ) = b + 1 + 1 by simp, Nat.succ_ne_zero, ite_false, ite_true,
    Nat.add_eq_right, zero_sub, neg_zero, sub_zero, Nat.factorial_zero, Nat.cast_one, inv_one,
    one_mul, Nat.factorial_succ]
  push_cast
  field_simp [hbf, show ((b : ℚ) + 1) ≠ 0 by positivity,
    show ((b : ℚ) + 1 + 1) ≠ 0 by positivity]

/-- **Depth-$1$ Swap Symmetry**: for all $a, b \in \mathbb{N}$,
$$\frac{1}{b!} G\binom{a + 1}{b} = \frac{1}{a!} G\binom{b + 1}{a}.$$ -/
theorem inv_factorial_smul_cmesDepthOne_symm (a b : ℕ) :
    (b.factorial : ℚ)⁻¹ • cmesDepthOne (Nat.toPNat' (a + 1)) b =
      (a.factorial : ℚ)⁻¹ • cmesDepthOne (Nat.toPNat' (b + 1)) a := by
  ext N; rcases N with _ | N
  · simp only [PowerSeries.coeff_smul, smul_eq_mul, coeff_zero_cmesDepthOne]
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact inv_factorial_mul_cmesDepthOneConst_zero_succ b
    · exact (inv_factorial_mul_cmesDepthOneConst_zero_succ a).symm
    · simp [cmesDepthOneConst_def]
  · simp only [cmesDepthOne_def, PowerSeries.coeff_smul, smul_eq_mul, map_add, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero N), zero_add, coeff_biBracket, List.length_singleton,
      Fin.prod_univ_one, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, Finset.mul_sum,
      show ((Nat.toPNat' (a + 1) : ℕ) - 1) = a by simp,
      show ((Nat.toPNat' (b + 1) : ℕ) - 1) = b by simp]
    have hswap : ∀ uv ∈ stanleyPartitions 1 (N + 1),
        (uv.2, uv.1) ∈ stanleyPartitions 1 (N + 1) :=
      fun _ huv ↦ let ⟨_, hu, hv, hs⟩ := mem_stanleyPartitions.mp huv
        mem_stanleyPartitions.mpr ⟨fun _ _ _ ↦ by omega, hv, hu,
          by simpa [Fin.sum_univ_one, mul_comm] using hs⟩
    exact Finset.sum_bij' (fun uv _ ↦ (uv.2, uv.1)) (fun uv _ ↦ (uv.2, uv.1)) hswap hswap
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by ring)

private lemma cmesDepthOneConst_one_zero : cmesDepthOneConst 1 0 = 1 / 2 := by
  simp only [cmesDepthOneConst_def, PNat.val_ofNat, ↓reduceIte, Nat.factorial_one, Nat.cast_one,
    mul_one, Nat.zero_add, bernoulli_one]
  norm_num

private lemma cmesDepthOneConst_two_zero : cmesDepthOneConst 2 0 = -(1 / 24) := by
  simp only [cmesDepthOneConst_def, PNat.val_ofNat, ↓reduceIte, OfNat.ofNat_ne_one, sub_zero,
    Nat.factorial_two, Nat.cast_ofNat, bernoulli_two]
  norm_num

private lemma coeff_biBracket_one_zero (N : ℕ) :
    PowerSeries.coeff N (biBracket [(1, 0)]) = ((stanleyPartitions 1 N).card : ℚ) := by
  simp [coeff_biBracket]

private lemma coeff_biBracket_two_zero (N : ℕ) :
    PowerSeries.coeff N (biBracket [(2, 0)]) =
      ∑ uv ∈ stanleyPartitions 1 N, (uv.2 0 : ℚ) := by
  simp [coeff_biBracket]

private lemma coeff_biBracket_one_one_zero (N : ℕ) :
    PowerSeries.coeff N (biBracket [(1, 0), (1, 0)]) = ((stanleyPartitions 2 N).card : ℚ) := by
  simp [coeff_biBracket, Fin.prod_univ_two]

private lemma card_stanleyPartitions_one_mul_eq (N : ℕ) :
    (∑ p ∈ Finset.antidiagonal N,
        ((stanleyPartitions 1 p.1).card : ℚ) * ((stanleyPartitions 1 p.2).card : ℚ)) +
      ((stanleyPartitions 1 N).card : ℚ) =
      (2 : ℚ) * ((stanleyPartitions 2 N).card : ℚ) +
        ∑ uv ∈ stanleyPartitions 1 N, (uv.2 0 : ℚ) := by
  let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N)).filter
      fun t ↦ t.1.1 * t.1.2 + t.2.1 * t.2.2 = N
  have hmemS : ∀ t : (ℕ × ℕ) × (ℕ × ℕ), t ∈ S ↔
      0 < t.1.1 ∧ 0 < t.1.2 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧
        t.1.1 * t.1.2 + t.2.1 * t.2.2 = N := by
    intro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨fun ⟨⟨⟨⟨hu₁, _⟩, ⟨hv₁, _⟩⟩, ⟨⟨hu₂, _⟩, ⟨hv₂, _⟩⟩⟩, hsum⟩ ↦
        ⟨hu₁, hv₁, hu₂, hv₂, hsum⟩,
      fun ⟨hu₁, hv₁, hu₂, hv₂, hsum⟩ ↦ ?_⟩
    have h1 : u₁ * v₁ ≤ N := by omega
    have h2 : u₂ * v₂ ≤ N := by omega
    exact ⟨⟨⟨⟨hu₁, le_trans (Nat.le_mul_of_pos_right _ hv₁) h1⟩,
             ⟨hv₁, le_trans (Nat.le_mul_of_pos_left _ hu₁) h1⟩⟩,
            ⟨⟨hu₂, le_trans (Nat.le_mul_of_pos_right _ hv₂) h2⟩,
             ⟨hv₂, le_trans (Nat.le_mul_of_pos_left _ hu₂) h2⟩⟩⟩, hsum⟩
  have hsum_antidiag :
      ∑ p ∈ Finset.antidiagonal N,
        (stanleyPartitions 1 p.1).card * (stanleyPartitions 1 p.2).card = S.card := by
    have hsigma :
        ((Finset.antidiagonal N).sigma
          (fun p ↦ stanleyPartitions 1 p.1 ×ˢ stanleyPartitions 1 p.2)).card = S.card := by
      refine Finset.card_bij
        (fun x _ ↦ ((x.2.1.1 0, x.2.1.2 0), (x.2.2.1 0, x.2.2.2 0))) ?_ ?_ ?_
      · intro ⟨⟨n₁, n₂⟩, ⟨uv₁, uv₂⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          mem_stanleyPartitions, Fin.sum_univ_one] at hx
        rw [hmemS]
        exact ⟨hx.2.1.2.1 0, hx.2.1.2.2.1 0, hx.2.2.2.1 0, hx.2.2.2.2.1 0,
          by rw [hx.2.1.2.2.2, hx.2.2.2.2.2, hx.1]⟩
      · intro ⟨⟨n₁, n₂⟩, ⟨uv₁, uv₂⟩⟩ hx₁ ⟨⟨m₁, m₂⟩, ⟨xy₁, xy₂⟩⟩ hx₂ heq
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          mem_stanleyPartitions, Fin.sum_univ_one] at hx₁ hx₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨hu₁, hv₁⟩, ⟨hu₂, hv₂⟩⟩
        have hn₁ : n₁ = m₁ := by rw [← hx₁.2.1.2.2.2, ← hx₂.2.1.2.2.2, hu₁, hv₁]
        have hn₂ : n₂ = m₂ := by rw [← hx₁.2.2.2.2.2, ← hx₂.2.2.2.2.2, hu₂, hv₂]
        have huv₁ : uv₁ = xy₁ := Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact hu₁)
          (funext fun i ↦ by rw [Fin.eq_zero i]; exact hv₁)
        have huv₂ : uv₂ = xy₂ := Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact hu₂)
          (funext fun i ↦ by rw [Fin.eq_zero i]; exact hv₂)
        subst hn₁ hn₂ huv₁ huv₂; rfl
      · intro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ ht
        rcases (hmemS _).mp ht with ⟨hu₁, hv₁, hu₂, hv₂, hsum⟩
        refine ⟨⟨(u₁ * v₁, u₂ * v₂),
          ((fun _ ↦ u₁, fun _ ↦ v₁), (fun _ ↦ u₂, fun _ ↦ v₂))⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_antidiagonal, Finset.mem_product,
          mem_stanleyPartitions, Fin.sum_univ_one]
        exact ⟨hsum, ⟨fun i j hij ↦ by omega, fun _ ↦ hu₁, fun _ ↦ hv₁, trivial⟩,
          ⟨fun i j hij ↦ by omega, fun _ ↦ hu₂, fun _ ↦ hv₂, trivial⟩⟩
    rw [Finset.card_sigma] at hsigma
    simpa [Finset.card_product] using hsigma
  let Sgt := S.filter fun t ↦ t.2.1 < t.1.1
  let Slt := S.filter fun t ↦ t.1.1 < t.2.1
  let Seq := S.filter fun t ↦ t.1.1 = t.2.1
  have hpart : S.card = Sgt.card + Slt.card + Seq.card := by
    have hdisj1 : Disjoint Sgt Slt := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
    have hdisj2 : Disjoint (Sgt ∪ Slt) Seq :=
      Finset.disjoint_left.mpr fun t ht heq ↦ by
        simp only [Sgt, Slt, Seq, Finset.mem_union, Finset.mem_filter] at ht heq
        omega
    have hunion : (Sgt ∪ Slt) ∪ Seq = S := by
      ext t; simp only [Sgt, Slt, Seq, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_trichotomy t.1.1 t.2.1 with hlt | heq | hgt
        · exact Or.inl (Or.inr ⟨h, hlt⟩)
        · exact Or.inr ⟨h, heq⟩
        · exact Or.inl (Or.inl ⟨h, hgt⟩)
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hcard_gt : Sgt.card = (stanleyPartitions 2 N).card := by
    refine Finset.card_bij
      (fun t _ ↦ (![t.1.1, t.2.1], ![t.1.2, t.2.2])) ?_ ?_ ?_
    · intro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ ht
      simp only [Sgt, Finset.mem_filter, hmemS] at ht
      rcases ht with ⟨⟨hu₁, hv₁, hu₂, hv₂, hsum⟩, hgt⟩
      refine mem_stanleyPartitions.mpr ⟨?_, ?_, ?_, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all
      · intro i; fin_cases i <;> simp [hu₁, hu₂]
      · intro i; fin_cases i <;> simp [hv₁, hv₂]
      · simpa [Fin.sum_univ_two] using hsum
    · intro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ _ ⟨⟨u₁', v₁'⟩, ⟨u₂', v₂'⟩⟩ _ heq
      rcases Prod.ext_iff.mp heq with ⟨hu, hv⟩
      have h1 := congrFun hu 0; have h2 := congrFun hu 1
      have h3 := congrFun hv 0; have h4 := congrFun hv 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4
      subst h1 h2 h3 h4; rfl
    · intro ⟨u, v⟩ huv
      rcases mem_stanleyPartitions.mp huv with ⟨ha, hu, hv, hsum⟩
      rw [Fin.sum_univ_two] at hsum
      refine ⟨((u 0, v 0), (u 1, v 1)), ?_, ?_⟩
      · simp only [Sgt, Finset.mem_filter, hmemS]
        exact ⟨⟨hu 0, hv 0, hu 1, hv 1, hsum⟩, ha (by decide : (0 : Fin 2) < 1)⟩
      · ext i <;> fin_cases i <;> rfl
  have hcard_lt : Slt.card = Sgt.card := by
    refine Finset.card_bij (fun t _ ↦ (t.2, t.1)) ?_ ?_ ?_
    · intro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ ht
      simp only [Slt, Sgt, Finset.mem_filter, hmemS] at ht ⊢
      exact ⟨⟨ht.1.2.2.1, ht.1.2.2.2.1, ht.1.1, ht.1.2.1, by linarith [ht.1.2.2.2.2]⟩, ht.2⟩
    · intro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ _ ⟨⟨u₁', v₁'⟩, ⟨u₂', v₂'⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    · intro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ ht
      simp only [Slt, Sgt, Finset.mem_filter, hmemS] at ht ⊢
      exact ⟨((u₂, v₂), (u₁, v₁)),
        ⟨⟨ht.1.2.2.1, ht.1.2.2.2.1, ht.1.1, ht.1.2.1, by linarith [ht.1.2.2.2.2]⟩, ht.2⟩, rfl⟩
  have hcard_eq : Seq.card + (stanleyPartitions 1 N).card =
      ∑ uv ∈ stanleyPartitions 1 N, uv.2 0 := by
    have hsigma_eq :
        ((stanleyPartitions 1 N).sigma fun uv ↦ Finset.Icc 1 (uv.2 0 - 1)).card = Seq.card := by
      refine Finset.card_bij
        (fun x _ ↦ ((x.1.1 0, x.2), (x.1.1 0, x.1.2 0 - x.2))) ?_ ?_ ?_
      · intro ⟨uv, v₁⟩ hx
        simp only [Finset.mem_sigma, mem_stanleyPartitions, Fin.sum_univ_one, Finset.mem_Icc] at hx
        rcases hx with ⟨⟨_, hu, hv, hsum⟩, hv₁1, hv₁le⟩
        simp only [Seq, Finset.mem_filter, hmemS]
        refine ⟨⟨hu 0, hv₁1, hu 0, by omega, ?_⟩, trivial⟩
        rw [← mul_add, Nat.add_sub_of_le (by omega), hsum]
      · intro ⟨uv, v₁⟩ hx₁ ⟨xy, w₁⟩ hx₂ heq
        simp only [Finset.mem_sigma, mem_stanleyPartitions, Fin.sum_univ_one,
          Finset.mem_Icc] at hx₁ hx₂
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨hu, hv₁⟩, ⟨_, hv₂⟩⟩
        have hv_eq : uv.2 0 = xy.2 0 := by omega
        have huv : uv = xy := Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]; exact hu)
          (funext fun i ↦ by rw [Fin.eq_zero i]; exact hv_eq)
        subst huv hv₁; rfl
      · intro ⟨⟨u₁, v₁⟩, ⟨u₂, v₂⟩⟩ ht
        simp only [Seq, Finset.mem_filter, hmemS] at ht
        rcases ht with ⟨⟨hu₁, hv₁, _, hv₂, hsum⟩, rfl⟩
        refine ⟨⟨(fun _ ↦ u₁, fun _ ↦ v₁ + v₂), v₁⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, mem_stanleyPartitions, Fin.sum_univ_one, Finset.mem_Icc]
          exact ⟨⟨fun i j hij ↦ by omega, fun _ ↦ hu₁, fun _ ↦ by omega, by rw [mul_add, hsum]⟩,
            hv₁, by omega⟩
        · simp
    rw [Finset.card_sigma] at hsigma_eq
    rw [← hsigma_eq, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun uv huv ↦ ?_
    have hv : 0 < uv.2 0 := (mem_stanleyPartitions.mp huv).2.2.1 0
    simp only [Nat.card_Icc, Nat.add_sub_cancel]; omega
  have hnat :
      (∑ p ∈ Finset.antidiagonal N,
          (stanleyPartitions 1 p.1).card * (stanleyPartitions 1 p.2).card) +
        (stanleyPartitions 1 N).card =
      2 * (stanleyPartitions 2 N).card + ∑ uv ∈ stanleyPartitions 1 N, uv.2 0 := by
    rw [hsum_antidiag, hpart, hcard_lt, hcard_gt]; omega
  exact_mod_cast hnat

/-- **Base Case 2 (Weight-$2$ Stuffle Cancellation with Bernoulli Constant Term)**:
$$G(1)^2 - G(2) = \frac{7}{24} + 2\, g(1, 1),$$
matching the stuffle product $G(1)^2 = 2 G(1, 1) + G(2)$ and illustrating the exact role of the
Bernoulli constant term $\mathrm{cmesDepthOneConst}(1, 0) = \frac{1}{2}$ in absorbing the
$2 \cdot \frac{1}{2} g(1) = g(1)$ cross term against the diagonal term of $g(1)^2$. -/
theorem cmesDepthOne_one_sq_sub_two :
    cmesDepthOne 1 0 ^ 2 - cmesDepthOne 2 0 =
      PowerSeries.C (7 / 24) + (2 : ℚ) • biBracket [(1, 0), (1, 0)] := by
  ext N
  rw [sq, map_sub, PowerSeries.coeff_mul, map_add, PowerSeries.coeff_smul, smul_eq_mul]
  rcases N with _ | N
  · rw [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_zero_cmesDepthOne,
      coeff_zero_cmesDepthOne, cmesDepthOneConst_one_zero, cmesDepthOneConst_two_zero,
      PowerSeries.coeff_zero_C, coeff_zero_biBracket_cons]
    norm_num
  · have hcoeff0 : PowerSeries.coeff 0 (cmesDepthOne 1 0) = 1 / 2 := by
      rw [coeff_zero_cmesDepthOne, cmesDepthOneConst_one_zero]
    have hcoeff_succ : ∀ k : ℕ, PowerSeries.coeff (k + 1) (cmesDepthOne 1 0) =
        ((stanleyPartitions 1 (k + 1)).card : ℚ) := fun k ↦ by
      rw [cmesDepthOne_def, map_add, PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero k),
        zero_add, coeff_biBracket_one_zero]
    have hsum :
        ∑ p ∈ Finset.antidiagonal (N + 1),
          PowerSeries.coeff p.1 (cmesDepthOne 1 0) * PowerSeries.coeff p.2 (cmesDepthOne 1 0) =
        ((stanleyPartitions 1 (N + 1)).card : ℚ) +
          ∑ p ∈ Finset.antidiagonal (N + 1),
            ((stanleyPartitions 1 p.1).card : ℚ) * ((stanleyPartitions 1 p.2).card : ℚ) := by
      have hsplit : ∀ p ∈ Finset.antidiagonal (N + 1),
          PowerSeries.coeff p.1 (cmesDepthOne 1 0) * PowerSeries.coeff p.2 (cmesDepthOne 1 0) =
            (if p.1 = 0 then (1 / 2 : ℚ) * ((stanleyPartitions 1 p.2).card : ℚ) else 0) +
            (if p.2 = 0 then ((stanleyPartitions 1 p.1).card : ℚ) * (1 / 2 : ℚ) else 0) +
            ((stanleyPartitions 1 p.1).card : ℚ) * ((stanleyPartitions 1 p.2).card : ℚ) := by
        intro ⟨n₁, n₂⟩ hp
        have hadd := Finset.mem_antidiagonal.mp hp
        rcases n₁ with _ | n₁ <;> rcases n₂ with _ | n₂
        · omega
        · rw [hcoeff0, hcoeff_succ, stanleyPartitions_succ_zero 0]; simp
        · rw [hcoeff0, hcoeff_succ, stanleyPartitions_succ_zero 0]; simp
        · rw [hcoeff_succ, hcoeff_succ]; simp
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : (∑ p ∈ Finset.antidiagonal (N + 1),
          if p.1 = 0 then (1 / 2 : ℚ) * ((stanleyPartitions 1 p.2).card : ℚ) else 0) =
          (1 / 2 : ℚ) * ((stanleyPartitions 1 (N + 1)).card : ℚ) := by
        rw [Finset.sum_eq_single (0, N + 1)]
        · simp
        · intro ⟨a, b⟩ hab hne
          have hsum' := Finset.mem_antidiagonal.mp hab
          have ha : a ≠ 0 := fun ha0 ↦ hne (Prod.ext ha0 (by omega))
          simp [ha]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (zero_add _)) h
      have h2 : (∑ p ∈ Finset.antidiagonal (N + 1),
          if p.2 = 0 then ((stanleyPartitions 1 p.1).card : ℚ) * (1 / 2 : ℚ) else 0) =
          ((stanleyPartitions 1 (N + 1)).card : ℚ) * (1 / 2 : ℚ) := by
        rw [Finset.sum_eq_single (N + 1, 0)]
        · simp
        · intro ⟨a, b⟩ hab hne
          have hsum' := Finset.mem_antidiagonal.mp hab
          have hb : b ≠ 0 := fun hb0 ↦ hne (Prod.ext (by omega) hb0)
          simp [hb]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h
      rw [h1, h2]; ring
    rw [hsum, cmesDepthOne_def, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C,
      ite_eq_right (Nat.succ_ne_zero N), ite_eq_right (Nat.succ_ne_zero N), zero_add, zero_add,
      coeff_biBracket_two_zero, coeff_biBracket_one_one_zero]
    linarith [card_stanleyPartitions_one_mul_eq (N + 1)]

/-- **Sharpness Counterexample 1 (Omitting Bernoulli Constant Terms Breaks Stuffle)**:
the bare depth-$1$ bracket $g(1)$ fails the stuffle product identity
$g(1)^2 = 2 g(1, 1) + g(2)$ because comparing $q^1$-coefficients yields $0 \ne 1$. -/
theorem bracket_one_sq_ne_stuffle :
    bracket [1] ^ 2 ≠ (2 : ℚ) • bracket [1, 1] + bracket [2] := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  have h20 : stanleyPartitions 2 1 = ∅ := by
    ext uv
    simp only [mem_stanleyPartitions, Finset.notMem_empty, iff_false, not_and]
    intro ha hu hv hsum
    rw [Fin.sum_univ_two] at hsum
    have hlt : uv.1 1 < uv.1 0 := ha (by decide : (0 : Fin 2) < 1)
    have h0 : 0 < uv.1 1 := hu 1
    have hv0 : 0 < uv.2 0 := hv 0
    have hv1 : 0 < uv.2 1 := hv 1
    nlinarith
  have h01 : PowerSeries.coeff 0 (bracket [1]) = 0 := by
    change PowerSeries.coeff 0 (biBracket [(1, 0)]) = 0
    exact coeff_zero_biBracket_cons (1, 0) []
  have hlhs : PowerSeries.coeff 1 (bracket [1] ^ 2) = 0 := by
    rw [sq, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab ↦ ?_
    have hadd := Finset.mem_antidiagonal.mp hab
    rcases a with _ | a
    · simp [h01]
    · have hb : b = 0 := by omega
      simp [hb, h01]
  have hrhs1 : PowerSeries.coeff 1 (bracket [1, 1]) = 0 := by
    change PowerSeries.coeff 1 (biBracket [(1, 0), (1, 0)]) = 0
    rw [coeff_biBracket_one_one_zero, h20]; simp
  have hrhs2 : PowerSeries.coeff 1 (bracket [2]) = 1 := by
    change PowerSeries.coeff 1 (biBracket [(2, 0)]) = 1
    rw [coeff_biBracket_two_zero, stanleyPartitions_one_one]; simp
  rw [hlhs, map_add, PowerSeries.coeff_smul, smul_eq_mul, hrhs1, hrhs2] at h1
  norm_num at h1

/-- **Sharpness Counterexample 2 (Non-Tautology of `IsCombinatorialMESMorphism`)**:
the counit-induced algebra morphism `BiStuffleAlgebra →ₐ[ℚ] PowerSeries ℚ` fails
`IsCombinatorialMESMorphism`. -/
theorem not_isCombinatorialMESMorphism_counit :
    ¬ IsCombinatorialMESMorphism
      ((Algebra.ofId ℚ (PowerSeries ℚ)).comp biCounitAlgHom) := by
  rintro ⟨_, hdepth1, _⟩
  have h1 := congrArg (PowerSeries.coeff 1) (hdepth1 1 0)
  simp [cmesDepthOne_def, stanleyPartitions_one_one] at h1

end BaseCasesAndSharpness

end MultipleZeta
