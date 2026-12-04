module

public import PaperLib.RingTheory.WordSeries.Jacobi

/-!
# Noncommutative Cyclic Chain Rule and Jacobi Coordinate-Change Invariance

Split cyclic derivative (`cyclicDerivSplit`), the noncommutative cyclic chain rule
(`cyclicDeriv_subst`), and formal coordinate-change invariance of `jacobiIdeal` and
`JacobiAlgebra` on `TauCeti.WordSeries ι R`.

## Main declarations
- `TauCeti.WordSeries.cyclicDerivSplit`
- `TauCeti.WordSeries.cyclicDerivSplit_mul_left`
- `TauCeti.WordSeries.cyclicDeriv_mul`
- `TauCeti.WordSeries.cyclicDerivSplit_mem_of_filtrationClosure`
- `TauCeti.WordSeries.cyclicDeriv_subst`
- `TauCeti.WordSeries.jacobiIdeal_formalSubstAlgEquiv`
- `TauCeti.WordSeries.jacobiAlgebraFormalSubstEquiv`
- `TauCeti.WordSeries.jacobiIdeal_eq_of_cyclicDeriv_eq`
- `TauCeti.WordSeries.jacobiAlgebraAlgEquivOfCyclicDerivEq`
-/

public section

noncomputable section

namespace TauCeti.WordSeries
section ChainRuleAndInvariance
variable {ι R : Type*}

private lemma len_mul_of_mem {w : FreeMonoid ι} {p : FreeMonoid ι × FreeMonoid ι}
    (hp : p ∈ Finset.mulAntidiagonal w) :
    p.1.toList.length + p.2.toList.length = w.toList.length := by
  simpa only [FreeMonoid.toList_mul, List.length_append] using
    congrArg (fun v : FreeMonoid ι ↦ v.toList.length) (Finset.mem_mulAntidiagonal.mp hp)

private lemma split1_facts {i : ι} {p₁ q₂ s₁ s₂ : FreeMonoid ι}
    (hs : s₁ * s₂ = q₂ * FreeMonoid.of i * p₁) (hlt : q₂.toList.length < s₁.toList.length) :
    let d := FreeMonoid.ofList (p₁.toList.take (s₁.toList.length - q₂.toList.length - 1))
    q₂ * FreeMonoid.of i * d = s₁ ∧ d * s₂ = p₁ := by
  have hlist : s₁.toList ++ s₂.toList = (q₂.toList ++ [i]) ++ p₁.toList := by
    simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc] using
      congrArg FreeMonoid.toList hs
  have hge : (q₂.toList ++ [i]).length ≤ s₁.toList.length := by simp; omega
  have hm : s₁.toList.length - (q₂.toList ++ [i]).length =
      s₁.toList.length - q₂.toList.length - 1 := by simp; omega
  have h1 := congrArg (List.take s₁.toList.length) hlist
  rw [List.take_left, List.take_append, List.take_of_length_le hge, hm] at h1
  have h2 := congrArg (List.drop s₁.toList.length) hlist
  rw [List.drop_left, List.drop_append, List.drop_eq_nil_of_le hge, List.nil_append, hm] at h2
  exact ⟨FreeMonoid.ext (by simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of] using h1.symm),
    FreeMonoid.ext (by simp only [FreeMonoid.toList_mul]; rw [h2, List.take_append_drop])⟩

private lemma split2_facts {i : ι} {p₁ q₂ s₁ s₂ : FreeMonoid ι}
    (hs : s₁ * s₂ = q₂ * FreeMonoid.of i * p₁) (hle : s₁.toList.length ≤ q₂.toList.length) :
    let c := FreeMonoid.ofList (q₂.toList.drop s₁.toList.length)
    s₁ * c = q₂ ∧ c * FreeMonoid.of i * p₁ = s₂ := by
  have hlist : s₁.toList ++ s₂.toList = q₂.toList ++ ([i] ++ p₁.toList) := by
    simpa [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc] using
      congrArg FreeMonoid.toList hs
  have h1 := congrArg (List.take s₁.toList.length) hlist
  rw [List.take_left, List.take_append, show s₁.toList.length - q₂.toList.length = 0 by omega,
    List.take_zero, List.append_nil] at h1
  have h2 := congrArg (List.drop s₁.toList.length) hlist
  rw [List.drop_left, List.drop_append, show s₁.toList.length - q₂.toList.length = 0 by omega,
    List.drop_zero] at h2
  exact ⟨FreeMonoid.ext (by
      simp only [FreeMonoid.toList_mul]; nth_rw 1 [h1]; exact List.take_append_drop _ _),
    FreeMonoid.ext (by
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.append_assoc]; exact h2.symm)⟩

section SplitOps
variable [CommSemiring R]

/-- Split cyclic derivative `∂_i(f | h)` placing `h` in the cyclic slot opened by `∂_i f`. -/
def cyclicDerivSplit (i : ι) : WordSeries ι R →ₗ[R] WordSeries ι R →ₗ[R] WordSeries ι R where
  toFun f :=
    { toFun := fun h ↦ mk fun w ↦ ∑ p ∈ Finset.mulAntidiagonal w,
        ∑ q ∈ Finset.mulAntidiagonal p.2, coeff (q.2 * FreeMonoid.of i * p.1) f * coeff q.1 h
      map_add' := fun _ _ ↦ by ext w; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext w; simp [coeff_smul, smul_eq_mul, mul_left_comm, Finset.mul_sum] }
  map_add' _ _ := by ext h w; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext h w; simp [coeff_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem cyclicDerivSplit_def (i : ι) (f h : WordSeries ι R) :
    cyclicDerivSplit i f h = mk fun w ↦ ∑ p ∈ Finset.mulAntidiagonal w,
      ∑ q ∈ Finset.mulAntidiagonal p.2,
        coeff (q.2 * FreeMonoid.of i * p.1) f * coeff q.1 h := by rfl

@[simp] theorem coeff_cyclicDerivSplit (i : ι) (f h : WordSeries ι R) (w : FreeMonoid ι) :
    coeff w (cyclicDerivSplit i f h) = ∑ p ∈ Finset.mulAntidiagonal w,
      ∑ q ∈ Finset.mulAntidiagonal p.2, coeff (q.2 * FreeMonoid.of i * p.1) f * coeff q.1 h := by
  rw [cyclicDerivSplit_def, coeff_mk]

@[simp] theorem cyclicDerivSplit_one_right (i : ι) (f : WordSeries ι R) :
    cyclicDerivSplit i f 1 = cyclicDeriv i f := by
  classical ext w; rw [coeff_cyclicDerivSplit, coeff_cyclicDeriv]
  exact Finset.sum_congr rfl fun p _ ↦ by
    rw [Finset.sum_eq_single (1, p.2) (fun q hq hne ↦ by
        have hq1 : q.1 ≠ 1 := fun h1 ↦ hne (Prod.ext h1 (by
          have hm := Finset.mem_mulAntidiagonal.mp hq; rwa [h1, one_mul] at hm))
        simp [coeff_one, hq1])
      (fun h ↦ (h (Finset.mem_mulAntidiagonal.mpr (one_mul p.2))).elim)]; simp

@[simp] theorem cyclicDerivSplit_one_left (i : ι) (h : WordSeries ι R) :
    cyclicDerivSplit i 1 h = 0 := by
  classical ext w; rw [coeff_cyclicDerivSplit, coeff_zero]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  have hne : q.2 * FreeMonoid.of i * p.1 ≠ 1 := fun h1 ↦ by
    have hl := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) h1; simp at hl
  simp [coeff_one, hne]

private lemma eq_of_mul_of_eq_of {a b : FreeMonoid ι} {i j : ι}
    (h : a * FreeMonoid.of i * b = FreeMonoid.of j) : a = 1 ∧ b = 1 ∧ i = j := by
  have hlen := congrArg (fun v : FreeMonoid ι ↦ v.toList.length) h
  simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.length_append,
    List.length_singleton] at hlen
  obtain rfl : a = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  obtain rfl : b = 1 := FreeMonoid.ext (List.length_eq_zero_iff.mp (by omega))
  exact ⟨rfl, rfl, by simpa [FreeMonoid.ext_iff] using h⟩

theorem cyclicDerivSplit_X_left [DecidableEq ι] (i j : ι) (h : WordSeries ι R) :
    cyclicDerivSplit i (X j : WordSeries ι R) h = if j = i then h else 0 := by
  ext w; rw [coeff_cyclicDerivSplit]
  by_cases hij : j = i
  · subst hij; rw [ite_eq_left rfl, Finset.sum_eq_single (1, w)
      (fun p hp hp1 ↦ Finset.sum_eq_zero fun q _ ↦ by
        rw [coeff_X, ite_eq_right fun heq ↦ absurd (Prod.ext (eq_of_mul_of_eq_of heq).2.1 (by
          have hpm := Finset.mem_mulAntidiagonal.mp hp
          rwa [(eq_of_mul_of_eq_of heq).2.1, one_mul] at hpm)) hp1, zero_mul])
      (fun hm ↦ (hm (Finset.mem_mulAntidiagonal.mpr (one_mul w))).elim),
      Finset.sum_eq_single (w, 1) (fun q hq hqw ↦ by
        rw [coeff_X, ite_eq_right fun heq ↦ absurd (Prod.ext (by
          have hqm := Finset.mem_mulAntidiagonal.mp hq
          rwa [(eq_of_mul_of_eq_of heq).1, mul_one] at hqm) (eq_of_mul_of_eq_of heq).1) hqw,
          zero_mul])
      (fun hm ↦ (hm (Finset.mem_mulAntidiagonal.mpr (mul_one w))).elim)]; simp [coeff_X]
  · rw [ite_eq_right hij, coeff_zero]; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero
      fun _ _ ↦ by
        rw [coeff_X, ite_eq_right fun heq ↦ absurd (eq_of_mul_of_eq_of heq).2.2.symm hij, zero_mul]

/-- **Split cyclic Leibniz rule**: `∂_i(f * g | h) = ∂_i(f | g * h) + ∂_i(g | h * f)`. -/
theorem cyclicDerivSplit_mul_left (i : ι) (f g h : WordSeries ι R) :
    cyclicDerivSplit i (f * g) h =
      cyclicDerivSplit i f (g * h) + cyclicDerivSplit i g (h * f) := by
  ext w; rw [coeff_add, coeff_cyclicDerivSplit, coeff_cyclicDerivSplit, coeff_cyclicDerivSplit]
  let A := (Finset.mulAntidiagonal w).sigma fun p ↦ Finset.mulAntidiagonal p.2
  let SL := A.sigma fun pq ↦ Finset.mulAntidiagonal (pq.2.2 * FreeMonoid.of i * pq.1.1)
  let SR := A.sigma fun pq ↦ Finset.mulAntidiagonal pq.2.1
  have hL : (∑ p ∈ Finset.mulAntidiagonal w, ∑ q ∈ Finset.mulAntidiagonal p.2,
      coeff (q.2 * FreeMonoid.of i * p.1) (f * g) * coeff q.1 h) =
      ∑ x ∈ SL, coeff x.2.1 f * coeff x.2.2 g * coeff x.1.2.1 h := by
    symm; dsimp only [SL, A]; rw [Finset.sum_sigma, Finset.sum_sigma]; simp_rw [coeff_mul,
      Finset.sum_mul]
  have hR (A' B' C' : WordSeries ι R) :
      (∑ p ∈ Finset.mulAntidiagonal w, ∑ q ∈ Finset.mulAntidiagonal p.2,
        coeff (q.2 * FreeMonoid.of i * p.1) A' * coeff q.1 (B' * C')) =
      ∑ y ∈ SR, coeff (y.1.2.2 * FreeMonoid.of i * y.1.1.1) A' *
        (coeff y.2.1 B' * coeff y.2.2 C') := by
    symm; dsimp only [SR, A]; rw [Finset.sum_sigma, Finset.sum_sigma]; simp_rw [coeff_mul,
      Finset.mul_sum]
  rw [hL, hR f g h, hR g h f, ← Finset.sum_filter_add_sum_filter_not SL
    (fun x ↦ x.1.2.2.toList.length < x.2.1.toList.length)]
  congr 1
  · refine Finset.sum_nbij'
      (fun x ↦ ⟨⟨(FreeMonoid.ofList (x.1.1.1.toList.take
          (x.2.1.toList.length - x.1.2.2.toList.length - 1)), x.2.2 * x.1.2.1 * x.1.2.2),
        (x.2.2 * x.1.2.1, x.1.2.2)⟩, (x.2.2, x.1.2.1)⟩)
      (fun y ↦ ⟨⟨(y.1.1.1 * y.2.1, y.2.2 * y.1.2.2), (y.2.2, y.1.2.2)⟩,
        (y.1.2.2 * FreeMonoid.of i * y.1.1.1, y.2.1)⟩)
      (fun ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨s₁, s₂⟩⟩ hx ↦ by
        simp only [SL, A, Finset.mem_filter, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx
        obtain ⟨_, hd⟩ := split1_facts hx.1.2 hx.2
        exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_mulAntidiagonal.mpr
          (by rw [← mul_assoc _ _ q₂, ← mul_assoc _ s₂ q₁, hd, mul_assoc, hx.1.1.2, hx.1.1.1]),
          Finset.mem_mulAntidiagonal.mpr rfl⟩, Finset.mem_mulAntidiagonal.mpr rfl⟩)
      (fun ⟨⟨⟨P₁, P₂⟩, ⟨Q₁, Q₂⟩⟩, ⟨R₁, R₂⟩⟩ hy ↦ by
        simp only [SR, A, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hy
        simp only [SL, A, Finset.mem_filter, Finset.mem_sigma, Finset.mem_mulAntidiagonal]
        exact ⟨⟨⟨by rw [mul_assoc P₁, ← mul_assoc R₁, hy.2, hy.1.2, hy.1.1], trivial⟩,
          by simp [mul_assoc]⟩, by simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]⟩)
      (fun ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨s₁, s₂⟩⟩ hx ↦ by
        simp only [SL, A, Finset.mem_filter, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx
        obtain ⟨hs1, hd⟩ := split1_facts hx.1.2 hx.2
        exact Sigma.ext (Sigma.ext (Prod.ext hd hx.1.1.2) (heq_of_eq rfl))
          (heq_of_eq (Prod.ext hs1 rfl)))
      (fun ⟨⟨⟨P₁, P₂⟩, ⟨Q₁, Q₂⟩⟩, ⟨R₁, R₂⟩⟩ hy ↦ by
        simp only [SR, A, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hy
        have hP1 : FreeMonoid.ofList ((P₁ * R₁).toList.take
            ((Q₂ * FreeMonoid.of i * P₁).toList.length - Q₂.toList.length - 1)) = P₁ := by
          rw [show (Q₂ * FreeMonoid.of i * P₁).toList.length - Q₂.toList.length - 1 =
            P₁.toList.length by simp [FreeMonoid.toList_mul, FreeMonoid.toList_of]]
          exact FreeMonoid.ext (by simp)
        exact Sigma.ext (Sigma.ext (Prod.ext hP1 (by rw [hy.2, hy.1.2]))
          (heq_of_eq (Prod.ext hy.2 rfl))) (heq_of_eq rfl))
      (fun x hx ↦ by
        simp only [SL, A, Finset.mem_filter, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx
        dsimp only; rw [(split1_facts hx.1.2 hx.2).1]; ring)
  · refine Finset.sum_nbij'
      (fun x ↦ ⟨⟨(x.1.1.1, x.1.2.1 * x.2.1 * FreeMonoid.ofList (x.1.2.2.toList.drop
          x.2.1.toList.length)), (x.1.2.1 * x.2.1, FreeMonoid.ofList (x.1.2.2.toList.drop
          x.2.1.toList.length))⟩, (x.1.2.1, x.2.1)⟩)
      (fun y ↦ ⟨⟨(y.1.1.1, y.2.1 * y.2.2 * y.1.2.2), (y.2.1, y.2.2 * y.1.2.2)⟩,
        (y.2.2, y.1.2.2 * FreeMonoid.of i * y.1.1.1)⟩)
      (fun ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨s₁, s₂⟩⟩ hx ↦ by
        simp only [SL, A, Finset.mem_filter, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx
        obtain ⟨hsc, _⟩ := split2_facts hx.1.2 (not_lt.mp hx.2)
        exact Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_mulAntidiagonal.mpr
          (by rw [mul_assoc q₁, hsc, hx.1.1.2, hx.1.1.1]), Finset.mem_mulAntidiagonal.mpr rfl⟩,
          Finset.mem_mulAntidiagonal.mpr rfl⟩)
      (fun ⟨⟨⟨P₁, P₂⟩, ⟨Q₁, Q₂⟩⟩, ⟨R₁, R₂⟩⟩ hy ↦ by
        simp only [SR, A, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hy
        simp only [SL, A, Finset.mem_filter, Finset.mem_sigma, Finset.mem_mulAntidiagonal]
        exact ⟨⟨⟨by rw [hy.2, hy.1.2, hy.1.1], (mul_assoc _ _ _).symm⟩, by simp only [mul_assoc]⟩,
          by simp⟩)
      (fun ⟨⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩, ⟨s₁, s₂⟩⟩ hx ↦ by
        simp only [SL, A, Finset.mem_filter, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx
        obtain ⟨hsc, hs2⟩ := split2_facts hx.1.2 (not_lt.mp hx.2)
        exact Sigma.ext (Sigma.ext (Prod.ext rfl (by rw [mul_assoc, hsc, hx.1.1.2]))
          (heq_of_eq (Prod.ext rfl hsc))) (heq_of_eq (Prod.ext rfl hs2)))
      (fun ⟨⟨⟨P₁, P₂⟩, ⟨Q₁, Q₂⟩⟩, ⟨R₁, R₂⟩⟩ hy ↦ by
        simp only [SR, A, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hy
        have hc : FreeMonoid.ofList ((R₂ * Q₂).toList.drop R₂.toList.length) = Q₂ :=
          FreeMonoid.ext (by simp)
        exact Sigma.ext (Sigma.ext (Prod.ext rfl (by rw [hc, hy.2, hy.1.2]))
          (heq_of_eq (Prod.ext hy.2 hc))) (heq_of_eq rfl))
      (fun x hx ↦ by
        simp only [SL, A, Finset.mem_filter, Finset.mem_sigma, Finset.mem_mulAntidiagonal] at hx
        dsimp only; rw [(split2_facts hx.1.2 (not_lt.mp hx.2)).2]; ring)

theorem cyclicDeriv_mul (i : ι) (f g : WordSeries ι R) :
    cyclicDeriv i (f * g) = cyclicDerivSplit i f g + cyclicDerivSplit i g f := by
  simpa using cyclicDerivSplit_mul_left i f g 1

theorem cyclicDerivSplit_mem_filtration_left {i : ι} {n : ℕ} {f h : WordSeries ι R}
    (hf : f ∈ filtration (n + 1)) : cyclicDerivSplit i f h ∈ filtration n := by
  rw [mem_filtration] at hf ⊢; intro w hw; rw [coeff_cyclicDerivSplit]
  refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
  have := len_mul_of_mem hp; have := len_mul_of_mem hq; rw [hf _ (by simp; omega), zero_mul]

theorem cyclicDerivSplit_mem_filtration_right {i : ι} {n : ℕ} {f h : WordSeries ι R}
    (hh : h ∈ filtration n) : cyclicDerivSplit i f h ∈ filtration n := by
  rw [mem_filtration] at hh ⊢; intro w hw; rw [coeff_cyclicDerivSplit]
  refine Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ ?_
  have := len_mul_of_mem hp; have := len_mul_of_mem hq; rw [hh _ (by omega), mul_zero]

end SplitOps

section ChainRule
private lemma cyclicDerivSplit_monomial_mem_of_mem [CommRing R] {i : ι}
    {I : TwoSidedIdeal (WordSeries ι R)} : ∀ (l : List ι) {h : WordSeries ι R},
      h ∈ I → cyclicDerivSplit i (monomial (FreeMonoid.ofList l) (1 : R)) h ∈ I
  | [], _, _ => by simp [← one_eq_monomial_one, I.zero_mem]
  | j :: l, h, hh => by
    classical
    rw [show monomial (FreeMonoid.ofList (j :: l)) (1 : R) =
        X j * monomial (FreeMonoid.ofList l) 1 by
      rw [FreeMonoid.ofList_cons, X_eq_monomial, monomial_mul_monomial, one_mul],
      cyclicDerivSplit_mul_left, cyclicDerivSplit_X_left]
    refine I.add_mem ?_ (cyclicDerivSplit_monomial_mem_of_mem l (I.mul_mem_right _ _ hh))
    split_ifs <;> [exact I.mul_mem_left _ _ hh; exact I.zero_mem]

/-- Split cyclic derivative preserves filtration-closed two-sided ideals in its context arg. -/
theorem cyclicDerivSplit_mem_of_filtrationClosure [Finite ι] [CommRing R] {i : ι}
    {I : TwoSidedIdeal (WordSeries ι R)} (hI : filtrationClosure I = I)
    (a : WordSeries ι R) {h : WordSeries ι R} (hh : h ∈ I) : cyclicDerivSplit i a h ∈ I := by
  cases nonempty_fintype ι; rw [← hI, mem_filtrationClosure_iff]; intro n
  refine ⟨cyclicDerivSplit i (∑ u ∈ wordsOfLengthLt (n + 1), coeff u a • monomial u (1 : R)) h,
    ?_, ?_⟩
  · simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
    exact sum_mem fun u _ ↦ by
      rw [Algebra.smul_def, algebraMap_eq_C]
      exact I.mul_mem_left _ _ (by simpa using cyclicDerivSplit_monomial_mem_of_mem u.toList hh)
  · rw [← LinearMap.sub_apply, ← map_sub]
    exact cyclicDerivSplit_mem_filtration_left (sub_truncSum_mem_filtration (n + 1) a)

private lemma cyclicDerivSplit_lift_eq [CommSemiring R] (i : ι) (g : ι → WordSeries ι R) :
    ∀ (l : List ι) (h : WordSeries ι R),
      cyclicDerivSplit i (FreeMonoid.lift g (FreeMonoid.ofList l)) h =
        ∑ k : Fin l.length, cyclicDerivSplit i (g l[k])
          (FreeMonoid.lift g (FreeMonoid.ofList (l.drop (k.1 + 1))) * h *
            FreeMonoid.lift g (FreeMonoid.ofList (l.take k.1)))
  | [], _ => by simp
  | a :: l, h => by
    rw [FreeMonoid.ofList_cons, map_mul, cyclicDerivSplit_mul_left,
      cyclicDerivSplit_lift_eq i g l (h * FreeMonoid.lift g (FreeMonoid.of a))]
    refine Eq.trans ?_ (Fin.sum_univ_succ (n := l.length) fun k : Fin (a :: l).length ↦
      cyclicDerivSplit i (g (a :: l)[k])
        (FreeMonoid.lift g (FreeMonoid.ofList ((a :: l).drop (k.1 + 1))) * h *
          FreeMonoid.lift g (FreeMonoid.ofList ((a :: l).take k.1)))).symm
    congr 1
    · simp [mul_one]
    · exact Finset.sum_congr rfl fun k _ ↦ by
        simp [List.drop_succ_cons, List.take_succ_cons, FreeMonoid.ofList_cons, mul_assoc]

private lemma cyclicDeriv_subst_monomial_one [Fintype ι] [CommSemiring R] (i : ι)
    (u : FreeMonoid ι) {g : ι → WordSeries ι R} (hg : ∀ j, constantCoeff (g j) = 0) :
    cyclicDeriv i (subst (monomial u (1 : R)) g) =
      ∑ j : ι, cyclicDerivSplit i (g j) (subst (cyclicDeriv j (monomial u 1)) g) := by
  classical
  have h1 := cyclicDerivSplit_lift_eq i g u.toList 1
  rw [FreeMonoid.ofList_toList, cyclicDerivSplit_one_right,
    show FreeMonoid.lift g u = subst (monomial u (1 : R)) g by
      rw [subst_monomial hg, map_one, one_mul]] at h1
  have hterm (k : Fin u.toList.length) :
      FreeMonoid.lift g (FreeMonoid.ofList (u.toList.drop (k.1 + 1))) * 1 *
          FreeMonoid.lift g (FreeMonoid.ofList (u.toList.take k.1)) =
        subst (monomial (FreeMonoid.ofList (u.toList.drop (k.1 + 1) ++ u.toList.take k.1))
          (1 : R)) g := by rw [mul_one, ← map_mul, subst_monomial hg, map_one, one_mul]; rfl
  have hsum (j : ι) : subst (cyclicDeriv j (monomial u (1 : R))) g =
      ∑ k : Fin u.toList.length, if u.toList[k] = j then subst (monomial
        (FreeMonoid.ofList (u.toList.drop (k.1 + 1) ++ u.toList.take k.1)) (1 : R)) g else 0 := by
    rw [cyclicDeriv_monomial, ← substAlgHom_apply g hg, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [substAlgHom_apply, subst_zero]
  rw [h1]; simp_rw [hterm, hsum, map_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [Finset.sum_eq_single u.toList[k] (fun j _ hj ↦ by rw [ite_eq_right fun h ↦ hj h.symm,
      map_zero]) (fun h ↦ (h (Finset.mem_univ _)).elim)]; simp

/-- **Noncommutative cyclic chain rule**:
`cyclicDeriv i (subst f g) = ∑ j, cyclicDerivSplit i (g j) (subst (cyclicDeriv j f) g)`. -/
theorem cyclicDeriv_subst [Fintype ι] [CommRing R] (i : ι) (f : WordSeries ι R)
    {g : ι → WordSeries ι R} (hg : ∀ j, constantCoeff (g j) = 0) :
    cyclicDeriv i (subst f g) =
      ∑ j : ι, cyclicDerivSplit i (g j) (subst (cyclicDeriv j f) g) := by
  rw [← sub_eq_zero]; refine eq_zero_of_mem_filtration fun n ↦ ?_
  let f₀ := ∑ u ∈ wordsOfLengthLt (n + 1), coeff u f • monomial u (1 : R)
  have hbase : cyclicDeriv i (subst f₀ g) =
      ∑ j : ι, cyclicDerivSplit i (g j) (subst (cyclicDeriv j f₀) g) := by
    simp only [f₀, ← substAlgHom_apply g hg, map_sum, map_smul,
      Finset.sum_comm (s := Finset.univ)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [substAlgHom_apply, cyclicDeriv_subst_monomial_one i u hg, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [substAlgHom_apply]
  rw [show cyclicDeriv i (subst f g) -
      ∑ j : ι, cyclicDerivSplit i (g j) (subst (cyclicDeriv j f) g) =
      cyclicDeriv i (subst (f - f₀) g) -
        ∑ j : ι, cyclicDerivSplit i (g j) (subst (cyclicDeriv j (f - f₀)) g) by
    simp only [← substAlgHom_apply g hg, map_sub, Finset.sum_sub_distrib] at hbase ⊢
    rw [hbase]; abel]
  have hf₀ := sub_truncSum_mem_filtration (n + 1) f
  exact Ideal.sub_mem _ (cyclicDeriv_mem_filtration (subst_mem_filtration g hf₀))
    (Submodule.sum_mem _ fun j _ ↦ cyclicDerivSplit_mem_filtration_right
      (subst_mem_filtration g (cyclicDeriv_mem_filtration hf₀)))

private lemma jacobiIdeal_formalSubstAlgEquiv_le [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : WordSeries ι R) (g : ι → WordSeries ι R) (hg : ∀ i, constantCoeff (g i) = 0)
    (hu : IsUnit (linearPart g)) :
    jacobiIdeal (formalSubstAlgEquiv g hg hu f) ≤
      (formalSubstAlgEquiv g hg hu).toRingEquiv.mapTwoSidedIdeal (jacobiIdeal f) := by
  let e := formalSubstAlgEquiv g hg hu
  have hJ : filtrationClosure (e.toRingEquiv.mapTwoSidedIdeal (jacobiIdeal f)) =
      e.toRingEquiv.mapTwoSidedIdeal (jacobiIdeal f) := by
    rw [← mapTwoSidedIdeal_filtrationClosure_formalSubstAlgEquiv, filtrationClosure_jacobiIdeal]
  rw [jacobiIdeal_le_iff hJ]; intro i; rw [formalSubstAlgEquiv_apply, cyclicDeriv_subst i f hg]
  refine sum_mem fun j _ ↦ cyclicDerivSplit_mem_of_filtrationClosure hJ (g j) ?_
  rw [← formalSubstAlgEquiv_apply g hg hu]
  change e (cyclicDeriv j f) ∈ e.toRingEquiv.mapTwoSidedIdeal (jacobiIdeal f)
  rw [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap]
  simpa using cyclicDeriv_mem_jacobiIdeal f j

/-- **Coordinate-change invariance of `jacobiIdeal`** under `formalSubstAlgEquiv`. -/
theorem jacobiIdeal_formalSubstAlgEquiv [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : WordSeries ι R) (g : ι → WordSeries ι R) (hg : ∀ i, constantCoeff (g i) = 0)
    (hu : IsUnit (linearPart g)) :
    jacobiIdeal (formalSubstAlgEquiv g hg hu f) =
      (formalSubstAlgEquiv g hg hu).toRingEquiv.mapTwoSidedIdeal (jacobiIdeal f) := by
  refine le_antisymm (jacobiIdeal_formalSubstAlgEquiv_le f g hg hu) ?_
  let e := formalSubstAlgEquiv g hg hu
  have hu' : IsUnit (linearPart (formalInv g)) :=
    ⟨⟨linearPart (formalInv g), linearPart g,
      by rw [← linearPart_subst]; simp [formalInv_subst hg hu],
      by rw [← linearPart_subst]; simp [subst_formalInv hg hu]⟩, rfl⟩
  let e' := formalSubstAlgEquiv (formalInv g) (constantCoeff_formalInv g) hu'
  have he' (h : WordSeries ι R) : e' h = e.symm h := by
    rw [formalSubstAlgEquiv_apply, formalSubstAlgEquiv_symm_apply]
  have hrev := jacobiIdeal_formalSubstAlgEquiv_le (e f) (formalInv g)
    (constantCoeff_formalInv g) hu'
  rw [show e' (e f) = f by rw [he', e.symm_apply_apply]] at hrev
  intro x hx; rw [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap] at hx
  have hx' := hrev hx; rw [RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap] at hx'
  change e'.toRingEquiv.symm (e.toRingEquiv.symm x) ∈ jacobiIdeal (e f) at hx'
  rwa [show e'.toRingEquiv.symm (e.toRingEquiv.symm x) = x from e.symm.injective (by
    have h2 := e'.apply_symm_apply (e.toRingEquiv.symm x); rwa [he'] at h2)] at hx'

/-- **Jacobi algebra invariance under formal coordinate changes**. -/
def jacobiAlgebraFormalSubstEquiv [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : WordSeries ι R) (g : ι → WordSeries ι R) (hg : ∀ i, constantCoeff (g i) = 0)
    (hu : IsUnit (linearPart g)) :
    JacobiAlgebra f ≃ₐ[R] JacobiAlgebra (formalSubstAlgEquiv g hg hu f) :=
  let e := formalSubstAlgEquiv g hg hu
  AlgEquiv.ofAlgHom
    (jacobiLift f ((jacobiMk (e f)).comp e.toAlgHom) fun a ha ↦ by
      rw [TwoSidedIdeal.mem_ker]; change jacobiMk (e f) (e a) = 0
      rw [jacobiMk_eq_zero_iff, jacobiIdeal_formalSubstAlgEquiv, RingEquiv.mapTwoSidedIdeal_apply,
        TwoSidedIdeal.mem_comap]; change e.toRingEquiv.symm (e.toRingEquiv a) ∈ jacobiIdeal f
      rwa [e.toRingEquiv.symm_apply_apply])
    (jacobiLift (e f) ((jacobiMk f).comp e.symm.toAlgHom) fun b hb ↦ by
      rw [TwoSidedIdeal.mem_ker]; change jacobiMk f (e.symm b) = 0
      rw [jacobiMk_eq_zero_iff]; rw [jacobiIdeal_formalSubstAlgEquiv,
        RingEquiv.mapTwoSidedIdeal_apply, TwoSidedIdeal.mem_comap] at hb; exact hb)
    (AlgHom.ext fun x ↦ by obtain ⟨b, rfl⟩ := jacobiMk_surjective (e f) x; simp)
    (AlgHom.ext fun x ↦ by obtain ⟨a, rfl⟩ := jacobiMk_surjective f x; simp)

@[simp] theorem jacobiAlgebraFormalSubstEquiv_jacobiMk [Fintype ι] [DecidableEq ι] [CommRing R]
    (f : WordSeries ι R) (g : ι → WordSeries ι R) (hg : ∀ i, constantCoeff (g i) = 0)
    (hu : IsUnit (linearPart g)) (a : WordSeries ι R) :
    jacobiAlgebraFormalSubstEquiv f g hg hu (jacobiMk f a) =
      jacobiMk (formalSubstAlgEquiv g hg hu f) (formalSubstAlgEquiv g hg hu a) := by
  simp [jacobiAlgebraFormalSubstEquiv]

@[simp] theorem jacobiAlgebraFormalSubstEquiv_symm_jacobiMk [Fintype ι] [DecidableEq ι]
    [CommRing R] (f : WordSeries ι R) (g : ι → WordSeries ι R)
    (hg : ∀ i, constantCoeff (g i) = 0) (hu : IsUnit (linearPart g)) (b : WordSeries ι R) :
    (jacobiAlgebraFormalSubstEquiv f g hg hu).symm
        (jacobiMk (formalSubstAlgEquiv g hg hu f) b) =
      jacobiMk f ((formalSubstAlgEquiv g hg hu).symm b) := by
  simp [jacobiAlgebraFormalSubstEquiv]

/-- Two potentials with identical cyclic derivatives have identical completed Jacobi ideals. -/
theorem jacobiIdeal_eq_of_cyclicDeriv_eq [Ring R] {f g : WordSeries ι R}
    (h : ∀ i : ι, cyclicDeriv i f = cyclicDeriv i g) : jacobiIdeal f = jacobiIdeal g := by
  simp only [jacobiIdeal_def,
    show (Set.range fun i ↦ cyclicDeriv i f) = Set.range fun i ↦ cyclicDeriv i g from by
      ext x; simp [h]]

/-- Two potentials with identical cyclic derivatives have canonically isomorphic completed Jacobi
algebras. -/
def jacobiAlgebraAlgEquivOfCyclicDerivEq [CommRing R] {f g : WordSeries ι R}
    (h : ∀ i : ι, cyclicDeriv i f = cyclicDeriv i g) :
    JacobiAlgebra f ≃ₐ[R] JacobiAlgebra g :=
  Ideal.quotientEquivAlgOfEq R
    (congrArg TwoSidedIdeal.asIdeal (jacobiIdeal_eq_of_cyclicDeriv_eq h))

@[simp] theorem jacobiAlgebraAlgEquivOfCyclicDerivEq_jacobiMk [CommRing R]
    {f g : WordSeries ι R} (h : ∀ i : ι, cyclicDeriv i f = cyclicDeriv i g)
    (a : WordSeries ι R) :
    jacobiAlgebraAlgEquivOfCyclicDerivEq h (jacobiMk f a) = jacobiMk g a := by
  simp [jacobiAlgebraAlgEquivOfCyclicDerivEq, jacobiMk_apply]

@[simp] theorem jacobiAlgebraAlgEquivOfCyclicDerivEq_symm_jacobiMk [CommRing R]
    {f g : WordSeries ι R} (h : ∀ i : ι, cyclicDeriv i f = cyclicDeriv i g)
    (b : WordSeries ι R) :
    (jacobiAlgebraAlgEquivOfCyclicDerivEq h).symm (jacobiMk g b) = jacobiMk f b := by
  simp [jacobiAlgebraAlgEquivOfCyclicDerivEq, jacobiMk_apply]

end ChainRule
end ChainRuleAndInvariance
end TauCeti.WordSeries
