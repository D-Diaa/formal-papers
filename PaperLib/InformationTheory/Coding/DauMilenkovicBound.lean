module

public import PaperLib.InformationTheory.Coding.SubspaceRepair
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The Dau–Milenkovic Integer-Program Lower Bound on Reed–Solomon Linear Repair Bandwidth

This module proves the Dau–Milenkovic exponential-sum and convex integer-program lower bounds on
the download bandwidth of $B$-linear repair evaluation matrices for Reed–Solomon codes over finite
field extensions $K / B$ under standard Lean axioms:

1. **Dau–Milenkovic bound parameters**:
   `InformationTheory.dauMilenkovicL`, `InformationTheory.dauMilenkovicFloorExp`,
   `InformationTheory.dauMilenkovicCeilExp`, `InformationTheory.dauMilenkovicZeroCount`, and
   `InformationTheory.dauMilenkovicBound`.
2. **Double-counting exponential-sum inequality**:
   `InformationTheory.sum_pow_neg_finrank_le_dauMilenkovicL` proves that any $B$-linear repair
   evaluation matrix $M$ for coordinate $j^*$ of $\mathrm{RS}(\alpha, k')$ ($1 \le k' \le |I| - 1$)
   satisfies $\sum_{j \neq j^*} |B|^{-b_j} \le L(|K|, |I|, k')$.
3. **Supporting-hyperplane integer-program bound and power-of-$q$ attainment**:
   `InformationTheory.dauMilenkovicBound_le_sum_of_sum_zpow_le`,
   `InformationTheory.dauMilenkovicBound_le_of_isLinearRepairEvalMatrix`, and
   `InformationTheory.dauMilenkovicBound_eq_of_eq_pow`.

## Main declarations

* `InformationTheory.dauMilenkovicL`, `InformationTheory.dauMilenkovicFloorExp`,
  `InformationTheory.dauMilenkovicCeilExp`, `InformationTheory.dauMilenkovicZeroCount`,
  `InformationTheory.dauMilenkovicBound`
* `InformationTheory.sum_pow_neg_finrank_le_dauMilenkovicL`
* `InformationTheory.dauMilenkovicBound_le_sum_of_sum_zpow_le`
* `InformationTheory.dauMilenkovicBound_le_of_isLinearRepairEvalMatrix`
* `InformationTheory.dauMilenkovicBound_eq_of_eq_pow`
* `InformationTheory.dauMilenkovicBound_galoisField_two_two`,
  `InformationTheory.dauMilenkovicBound_strict_ceil_floor`
-/

public section

open Polynomial TauCeti

namespace InformationTheory

/-! ### Dau–Milenkovic Parameters -/

section Parameters

/-- The Dau–Milenkovic exponential-sum upper bound parameter
$L(q_K, n, k') := \frac{1}{q_K} \bigl((q_K - 1)(n - k' - 1) + n - 1\bigr)$. -/
noncomputable def dauMilenkovicL (qK n k' : ℕ) : ℝ :=
  (((qK : ℝ) - 1) * ((n : ℝ) - (k' : ℝ) - 1) + ((n : ℝ) - 1)) / (qK : ℝ)

/-- Definitional unfolding of `dauMilenkovicL`. -/
theorem dauMilenkovicL_def (qK n k' : ℕ) :
    dauMilenkovicL qK n k' =
      (((qK : ℝ) - 1) * ((n : ℝ) - (k' : ℝ) - 1) + ((n : ℝ) - 1)) / (qK : ℝ) := by rfl

/-- Evaluation lemma for `dauMilenkovicL`. -/
@[simp, grind =]
theorem dauMilenkovicL_apply (qK n k' : ℕ) :
    dauMilenkovicL qK n k' =
      (((qK : ℝ) - 1) * ((n : ℝ) - (k' : ℝ) - 1) + ((n : ℝ) - 1)) / (qK : ℝ) := by rfl

/-- The lower integer exponent $a := \lfloor \log_{q_B}(m' / L) \rfloor$ in the Dau–Milenkovic
bound. -/
noncomputable def dauMilenkovicFloorExp (qB m' : ℕ) (L : ℝ) : ℤ :=
  ⌊Real.logb (qB : ℝ) ((m' : ℝ) / L)⌋

/-- Definitional unfolding of `dauMilenkovicFloorExp`. -/
theorem dauMilenkovicFloorExp_def (qB m' : ℕ) (L : ℝ) :
    dauMilenkovicFloorExp qB m' L = ⌊Real.logb (qB : ℝ) ((m' : ℝ) / L)⌋ := by rfl

/-- The upper integer exponent $c := \lceil \log_{q_B}(m' / L) \rceil$ in the Dau–Milenkovic
bound. -/
noncomputable def dauMilenkovicCeilExp (qB m' : ℕ) (L : ℝ) : ℤ :=
  ⌈Real.logb (qB : ℝ) ((m' : ℝ) / L)⌉

/-- Definitional unfolding of `dauMilenkovicCeilExp`. -/
theorem dauMilenkovicCeilExp_def (qB m' : ℕ) (L : ℝ) :
    dauMilenkovicCeilExp qB m' L = ⌈Real.logb (qB : ℝ) ((m' : ℝ) / L)⌉ := by rfl

/-- The multiplicity $n_0$ of the lower exponent $a = \lfloor \log_{q_B}(m' / L) \rfloor$ in the
optimal integer-program solution of the Dau–Milenkovic bound. -/
noncomputable def dauMilenkovicZeroCount (qB m' : ℕ) (L : ℝ) : ℤ :=
  if dauMilenkovicFloorExp qB m' L = dauMilenkovicCeilExp qB m' L then (m' : ℤ)
  else ⌊(L - (m' : ℝ) * (qB : ℝ) ^ (-dauMilenkovicCeilExp qB m' L)) /
    ((qB : ℝ) ^ (-dauMilenkovicFloorExp qB m' L) -
      (qB : ℝ) ^ (-dauMilenkovicCeilExp qB m' L))⌋

/-- Definitional unfolding of `dauMilenkovicZeroCount`. -/
theorem dauMilenkovicZeroCount_def (qB m' : ℕ) (L : ℝ) :
    dauMilenkovicZeroCount qB m' L =
      if dauMilenkovicFloorExp qB m' L = dauMilenkovicCeilExp qB m' L then (m' : ℤ)
      else ⌊(L - (m' : ℝ) * (qB : ℝ) ^ (-dauMilenkovicCeilExp qB m' L)) /
        ((qB : ℝ) ^ (-dauMilenkovicFloorExp qB m' L) -
          (qB : ℝ) ^ (-dauMilenkovicCeilExp qB m' L))⌋ := by rfl

/-- The Dau–Milenkovic integer-program lower bound
$b_{\min}(q_B, m', L) := n_0\, a + (m' - n_0)\, c$. -/
noncomputable def dauMilenkovicBound (qB m' : ℕ) (L : ℝ) : ℤ :=
  dauMilenkovicZeroCount qB m' L * dauMilenkovicFloorExp qB m' L +
    ((m' : ℤ) - dauMilenkovicZeroCount qB m' L) * dauMilenkovicCeilExp qB m' L

/-- Definitional unfolding of `dauMilenkovicBound`. -/
theorem dauMilenkovicBound_def (qB m' : ℕ) (L : ℝ) :
    dauMilenkovicBound qB m' L =
      dauMilenkovicZeroCount qB m' L * dauMilenkovicFloorExp qB m' L +
        ((m' : ℤ) - dauMilenkovicZeroCount qB m' L) * dauMilenkovicCeilExp qB m' L := by rfl

end Parameters

/-! ### Exponential-Sum Double Counting and Integer-Program Lower Bound -/

section Bounds

/-- **Dau–Milenkovic exponential-sum inequality**: for any $B$-linear repair evaluation matrix $M$
for coordinate $j^*$ of $\mathrm{RS}(\alpha, k')$ with $1 \le k' \le |I| - 1$, the helper row ranks
$b_j = \dim_B \mathrm{span}_B \{M_{j, i} : i \in \kappa\}$ satisfy
$\sum_{j \in I \setminus \{j^*\}} |B|^{-b_j} \le L(|K|, |I|, k')$. -/
theorem sum_pow_neg_finrank_le_dauMilenkovicL {B K ι κ : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α)
    {k' : ℕ} (hk1 : 1 ≤ k') (hk2 : k' ≤ Fintype.card ι - 1)
    (jStar : ι) (M : Matrix ι κ K) (b : ℕ)
    (hM : IsLinearRepairEvalMatrix (reedSolomonCode α k') B jStar M b) :
    ∑ j ∈ Finset.univ.erase jStar,
      (Fintype.card B : ℝ) ^
        (-(Module.finrank B (Submodule.span B (Set.range (M j))) : ℤ)) ≤
      dauMilenkovicL (Fintype.card K) (Fintype.card ι) k' := by
  classical
  obtain ⟨hcols, hspan_star, _⟩ := isLinearRepairEvalMatrix_iff.mp hM
  have hk_le : k' ≤ Fintype.card ι := by omega
  have hfd : FiniteDimensional B K := ⟨⟨Finset.univ, by simp⟩⟩
  have htop : (⊤ : Submodule B K) ≤ Submodule.span B (Set.range (M jStar)) :=
    (Submodule.eq_top_of_finrank_eq hspan_star).ge
  let bRaw := Module.Basis.ofSpan htop
  have hbRaw_fin : Finite _ := Module.Finite.finite_basis bRaw
  let fι := @Fintype.ofFinite _ hbRaw_fin
  let eι := fι.equivFinOfCardEq (Module.finrank_eq_card_basis bRaw).symm
  let b₀ : Module.Basis (Fin (Module.finrank B K)) B K := bRaw.reindex eι
  have hν_ex : ∀ s : Fin (Module.finrank B K), ∃ i : κ, M jStar i = b₀ s := fun s ↦ by
    have hmem : bRaw (eι.symm s) ∈ Set.range (M jStar) :=
      Module.Basis.ofSpan_subset htop (Set.mem_range_self _)
    simpa [b₀] using hmem
  let ν : Fin (Module.finrank B K) → κ := fun s ↦ (hν_ex s).choose
  have hν : ∀ s, M jStar (ν s) = b₀ s := fun s ↦ (hν_ex s).choose_spec
  have hr_ex : ∀ i : κ, ∃ r : K[X], r ∈ Polynomial.degreeLT K (Fintype.card ι - k') ∧
      ∀ j : ι, (grsNodalUnit hα j : K) * r.eval (α j) = M j i := by
    intro i
    have hi := hcols i
    rw [euclideanDual_reedSolomonCode hα hk_le, mem_grsCode] at hi
    exact hi
  let r : κ → K[X] := fun i ↦ (hr_ex i).choose
  have hr_deg : ∀ i : κ, r i ∈ Polynomial.degreeLT K (Fintype.card ι - k') :=
    fun i ↦ (hr_ex i).choose_spec.1
  have hr_eval : ∀ i : κ, ∀ j : ι, (grsNodalUnit hα j : K) * (r i).eval (α j) = M j i :=
    fun i ↦ (hr_ex i).choose_spec.2
  let Φ : (Fin (Module.finrank B K) → B) → K[X] :=
    fun v ↦ ∑ s, C (algebraMap B K (v s)) * r (ν s)
  have hΦ_deg : ∀ v, Φ v ∈ Polynomial.degreeLT K (Fintype.card ι - k') := by
    intro v
    refine Submodule.sum_mem _ fun s _ ↦ ?_
    rw [← smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hr_deg (ν s))
  have hΦ_eval : ∀ v, ∀ j : ι,
      (grsNodalUnit hα j : K) * (Φ v).eval (α j) = ∑ s, v s • M j (ν s) := by
    intro v j
    simp only [Φ, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Algebra.smul_def, ← hr_eval (ν s) j]
    ring
  let V₀ : Finset (Fin (Module.finrank B K) → B) := Finset.univ.erase 0
  let H : Finset ι := Finset.univ.erase jStar
  have hroots_bound : ∀ v ∈ V₀,
      (H.filter fun j ↦ (Φ v).eval (α j) = 0).card ≤ Fintype.card ι - k' - 1 := by
    intro v hv
    have hv0 : v ≠ 0 := Finset.ne_of_mem_erase hv
    have hstar_ne : (grsNodalUnit hα jStar : K) * (Φ v).eval (α jStar) ≠ 0 := by
      rw [hΦ_eval v jStar]
      simp_rw [hν]
      intro h0
      apply hv0
      ext s
      exact linearIndependent_iff'.mp b₀.linearIndependent Finset.univ v h0 s (Finset.mem_univ s)
    have hΦ0 : Φ v ≠ 0 := fun h ↦ hstar_ne (by simp [h])
    have hdeg_lt : (Φ v).natDegree < Fintype.card ι - k' :=
      (natDegree_lt_iff_degree_lt hΦ0).mpr (mem_degreeLT.mp (hΦ_deg v))
    have himg : (H.filter fun j ↦ (Φ v).eval (α j) = 0).image α ⊆ (Φ v).roots.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter] at hj
      rw [Multiset.mem_toFinset, mem_roots hΦ0, IsRoot.def]
      exact hj.2
    calc (H.filter fun j ↦ (Φ v).eval (α j) = 0).card
        = ((H.filter fun j ↦ (Φ v).eval (α j) = 0).image α).card :=
          (Finset.card_image_of_injective _ hα).symm
      _ ≤ (Φ v).roots.toFinset.card := Finset.card_le_card himg
      _ ≤ Multiset.card (Φ v).roots := Multiset.toFinset_card_le _
      _ ≤ (Φ v).natDegree := card_roots' (Φ v)
      _ ≤ Fintype.card ι - k' - 1 := by omega
  have hker_nat : ∀ j ∈ H,
      Fintype.card B ^
          (Module.finrank B K -
            Module.finrank B (Submodule.span B (Set.range (M j)))) - 1 ≤
        (V₀.filter fun v ↦ (Φ v).eval (α j) = 0).card := by
    intro j _
    let Wj := Submodule.span B (Set.range (M j))
    let ψj : (Fin (Module.finrank B K) → B) →ₗ[B] Wj :=
      { toFun := fun v ↦ ⟨∑ s, v s • M j (ν s),
          Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν s, rfl⟩)⟩
        map_add' := fun v w ↦ by
          ext
          simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun c v ↦ by
          ext
          simp [smul_smul, Finset.smul_sum] }
    have hrk := LinearMap.finrank_range_add_finrank_ker ψj
    have hdom : Module.finrank B (Fin (Module.finrank B K) → B) = Module.finrank B K :=
      Module.finrank_fin_fun B
    have hrng : Module.finrank B (LinearMap.range ψj) ≤ Module.finrank B Wj :=
      Submodule.finrank_le _
    have hdim_ker : Module.finrank B K - Module.finrank B Wj ≤
        Module.finrank B (LinearMap.ker ψj) := by omega
    have hcard_ker : (Finset.univ.filter fun v ↦ v ∈ LinearMap.ker ψj).card =
        Fintype.card B ^ Module.finrank B (LinearMap.ker ψj) := by
      rw [← Fintype.card_subtype]
      exact Module.card_eq_pow_finrank (K := B) (V := LinearMap.ker ψj)
    have hsub_ker : ((Finset.univ.filter fun v ↦ v ∈ LinearMap.ker ψj).erase 0) ⊆
        V₀.filter fun v ↦ (Φ v).eval (α j) = 0 := by
      intro v hv
      simp only [V₀, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true] at hv ⊢
      refine ⟨hv.1, ?_⟩
      have hψ0 : (ψj v : K) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hv.2)
      dsimp [ψj] at hψ0
      rw [← hΦ_eval v j, mul_eq_zero] at hψ0
      exact hψ0.resolve_left (grsNodalUnit hα j).ne_zero
    have h0_mem :
        (0 : Fin (Module.finrank B K) → B) ∈ Finset.univ.filter fun v ↦ v ∈ LinearMap.ker ψj := by
      simp
    calc Fintype.card B ^ (Module.finrank B K - Module.finrank B Wj) - 1
        ≤ Fintype.card B ^ Module.finrank B (LinearMap.ker ψj) - 1 :=
          Nat.sub_le_sub_right (Nat.pow_le_pow_right Fintype.card_pos hdim_ker) 1
      _ = ((Finset.univ.filter fun v ↦ v ∈ LinearMap.ker ψj).erase 0).card := by
          rw [Finset.card_erase_of_mem h0_mem, hcard_ker]
      _ ≤ (V₀.filter fun v ↦ (Φ v).eval (α j) = 0).card := Finset.card_le_card hsub_ker
  have hdouble :
      ∑ j ∈ H, (Fintype.card B ^
          (Module.finrank B K -
            Module.finrank B (Submodule.span B (Set.range (M j)))) - 1) ≤
        (Fintype.card K - 1) * (Fintype.card ι - k' - 1) := by
    have h1 :
        ∑ j ∈ H, (Fintype.card B ^
            (Module.finrank B K -
              Module.finrank B (Submodule.span B (Set.range (M j)))) - 1) ≤
          ∑ j ∈ H, (V₀.filter fun v ↦ (Φ v).eval (α j) = 0).card :=
      Finset.sum_le_sum hker_nat
    have hswap :
        ∑ j ∈ H, (V₀.filter fun v ↦ (Φ v).eval (α j) = 0).card =
          ∑ v ∈ V₀, (H.filter fun j ↦ (Φ v).eval (α j) = 0).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    have h2 :
        ∑ v ∈ V₀, (H.filter fun j ↦ (Φ v).eval (α j) = 0).card ≤
          (Fintype.card K - 1) * (Fintype.card ι - k' - 1) := by
      have hsum_le : ∑ v ∈ V₀, (H.filter fun j ↦ (Φ v).eval (α j) = 0).card ≤
          ∑ _v ∈ V₀, (Fintype.card ι - k' - 1) := Finset.sum_le_sum hroots_bound
      rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ 0),
        Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ← Module.card_eq_pow_finrank (K := B) (V := K)] at hsum_le
      exact hsum_le
    exact h1.trans (hswap.le.trans h2)
  have hdoubleR :
      ((∑ j ∈ H, (Fintype.card B ^
          (Module.finrank B K -
            Module.finrank B (Submodule.span B (Set.range (M j)))) - 1) : ℕ) : ℝ) ≤
        (((Fintype.card K - 1) * (Fintype.card ι - k' - 1) : ℕ) : ℝ) :=
    Nat.cast_le.mpr hdouble
  have hqB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqB_ge1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hqK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcardK_eq : (Fintype.card K : ℝ) = (Fintype.card B : ℝ) ^ (Module.finrank B K : ℤ) := by
    rw [Module.card_eq_pow_finrank (K := B) (V := K)]
    norm_cast
  have hterm_le : ∀ j ∈ H,
      (Fintype.card K : ℝ) *
          (Fintype.card B : ℝ) ^
            (-(Module.finrank B (Submodule.span B (Set.range (M j))) : ℤ)) - 1 ≤
        ((Fintype.card B ^
          (Module.finrank B K -
            Module.finrank B (Submodule.span B (Set.range (M j)))) - 1 : ℕ) : ℝ) := by
    intro j _
    set bj := Module.finrank B (Submodule.span B (Set.range (M j)))
    have hpow_ge1 : 1 ≤ Fintype.card B ^ (Module.finrank B K - bj) :=
      Nat.one_le_pow _ _ Fintype.card_pos
    rw [Nat.cast_sub hpow_ge1, Nat.cast_pow, Nat.cast_one]
    have hexp_le : (Module.finrank B K : ℤ) - (bj : ℤ) ≤
        ((Module.finrank B K - bj : ℕ) : ℤ) := by omega
    have hzpow : (Fintype.card B : ℝ) ^ ((Module.finrank B K : ℤ) - (bj : ℤ)) ≤
        (Fintype.card B : ℝ) ^ (Module.finrank B K - bj) := by
      have h1 := zpow_le_zpow_right₀ hqB_ge1 hexp_le
      simpa using h1
    rw [zpow_sub₀ hqB_pos.ne', ← hcardK_eq, div_eq_mul_inv, ← zpow_neg] at hzpow
    linarith
  have hsum_le :
      (Fintype.card K : ℝ) *
          (∑ j ∈ H, (Fintype.card B : ℝ) ^
            (-(Module.finrank B (Submodule.span B (Set.range (M j))) : ℤ))) -
        ((Fintype.card ι - 1 : ℕ) : ℝ) ≤
        (((Fintype.card K - 1) * (Fintype.card ι - k' - 1) : ℕ) : ℝ) := by
    have h1 :
        ∑ j ∈ H, ((Fintype.card K : ℝ) *
            (Fintype.card B : ℝ) ^
              (-(Module.finrank B (Submodule.span B (Set.range (M j))) : ℤ)) - 1) ≤
          ((∑ j ∈ H, (Fintype.card B ^
            (Module.finrank B K -
              Module.finrank B (Submodule.span B (Set.range (M j)))) - 1) : ℕ) : ℝ) := by
      push_cast
      exact Finset.sum_le_sum hterm_le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ] at h1
    exact h1.trans hdoubleR
  have hn1 : 1 ≤ Fintype.card ι := by omega
  have hqK1 : 1 ≤ Fintype.card K := Fintype.card_pos
  have hcast1 : ((Fintype.card ι - 1 : ℕ) : ℝ) = (Fintype.card ι : ℝ) - 1 := by
    rw [Nat.cast_sub hn1, Nat.cast_one]
  have hcast2 : (((Fintype.card K - 1) * (Fintype.card ι - k' - 1) : ℕ) : ℝ) =
      ((Fintype.card K : ℝ) - 1) * ((Fintype.card ι : ℝ) - (k' : ℝ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub hqK1, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι - k'),
      Nat.cast_sub hk_le]
    ring
  rw [hcast1, hcast2] at hsum_le
  rw [dauMilenkovicL_def, le_div_iff₀ hqK_pos, mul_comm]
  linarith

private lemma zpow_neg_ge_linear {q : ℝ} (hq : 2 ≤ q) (a k : ℤ) :
    q ^ (-a) - ((k - a : ℤ) : ℝ) * (q ^ (-a) - q ^ (-(a + 1))) ≤ q ^ (-k) := by
  have hq_pos : 0 < q := by linarith
  have hq_nonneg : 0 ≤ q := hq_pos.le
  set r : ℤ := a + 1 - k
  have hr_bernoulli : 1 + (r : ℝ) * (q - 1) ≤ q ^ r := by
    rcases le_or_gt 0 r with hr0 | hr0
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hr0
      rw [hn]
      have hb := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) n
      have h1q : (1 : ℝ) + (q - 1) = q := by ring
      rw [h1q] at hb
      simpa [mul_comm] using hb
    · have hr_le : (r : ℝ) ≤ -1 := by
        have : r ≤ -1 := by omega
        exact_mod_cast this
      have hq1 : 0 ≤ q - 1 := by linarith
      have hmul : (r : ℝ) * (q - 1) ≤ (-1) * (q - 1) := mul_le_mul_of_nonneg_right hr_le hq1
      have hlin : 1 + (r : ℝ) * (q - 1) ≤ 0 := by linarith
      exact hlin.trans (zpow_nonneg hq_nonneg r)
  have hmul_pos : 0 ≤ q ^ (-(a + 1)) := zpow_nonneg hq_nonneg _
  have hstep := mul_le_mul_of_nonneg_left hr_bernoulli hmul_pos
  have hrhs : q ^ (-(a + 1)) * q ^ r = q ^ (-k) := by
    rw [← zpow_add₀ hq_pos.ne']
    congr 1
    dsimp [r]
    omega
  have hlhs : q ^ (-(a + 1)) * (1 + (r : ℝ) * (q - 1)) =
      q ^ (-a) - ((k - a : ℤ) : ℝ) * (q ^ (-a) - q ^ (-(a + 1))) := by
    have ha1 : q ^ (-a) = q ^ (-(a + 1)) * q := by
      rw [← zpow_add_one₀ hq_pos.ne']
      congr 1
      omega
    have hka : ((k - a : ℤ) : ℝ) = 1 - (r : ℝ) := by
      dsimp [r]
      push_cast
      ring
    rw [ha1, hka]
    ring
  linarith [hstep, hrhs, hlhs]

/-- **Dau–Milenkovic integer-program optimality**: for $q_B \ge 2$, $m' \ge 1$, $0 < L \le m'$, and
any integer tuple $f : J \to \mathbb{Z}$ on a finite set $J$ of size $m'$ satisfying
$\sum_{j \in J} q_B^{-f(j)} \le L$, the sum $\sum_{j \in J} f(j)$ is at least
`dauMilenkovicBound qB m' L`. -/
theorem dauMilenkovicBound_le_sum_of_sum_zpow_le {qB m' : ℕ} (hqB : 2 ≤ qB) (hm' : 1 ≤ m')
    {L : ℝ} (hL0 : 0 < L) (_hLm : L ≤ m') {J : Type*} [Fintype J] (hJ : Fintype.card J = m')
    (f : J → ℤ) (hsum : ∑ j : J, (qB : ℝ) ^ (-f j) ≤ L) :
    dauMilenkovicBound qB m' L ≤ ∑ j : J, f j := by
  set q : ℝ := (qB : ℝ)
  have hq2 : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast hqB
  have hq1 : 1 < q := by linarith
  have hq0 : 0 < q := by linarith
  set x : ℝ := Real.logb q ((m' : ℝ) / L)
  set a : ℤ := dauMilenkovicFloorExp qB m' L
  set c : ℤ := dauMilenkovicCeilExp qB m' L
  set S : ℤ := ∑ j : J, f j
  have hD_pos : 0 < q ^ (-a) - q ^ (-(a + 1)) := by
    rw [sub_pos]
    exact (zpow_lt_zpow_iff_right₀ hq1).mpr (by omega)
  have hlin_sum :
      (m' : ℝ) * q ^ (-a) - ((S - (m' : ℤ) * a : ℤ) : ℝ) * (q ^ (-a) - q ^ (-(a + 1))) ≤ L := by
    have hpoint : ∑ j : J, (q ^ (-a) - ((f j - a : ℤ) : ℝ) * (q ^ (-a) - q ^ (-(a + 1)))) ≤
        ∑ j : J, q ^ (-f j) :=
      Finset.sum_le_sum fun j _ ↦ zpow_neg_ge_linear hq2 a (f j)
    have hsum_eq :
        ∑ j : J, (q ^ (-a) - ((f j - a : ℤ) : ℝ) * (q ^ (-a) - q ^ (-(a + 1)))) =
          (m' : ℝ) * q ^ (-a) - ((S - (m' : ℤ) * a : ℤ) : ℝ) * (q ^ (-a) - q ^ (-(a + 1))) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, hJ,
        nsmul_eq_mul]
      push_cast [S]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hJ, nsmul_eq_mul]
    exact hsum_eq ▸ hpoint.trans hsum
  have hac_le : a ≤ c := Int.floor_le_ceil x
  have hca_le : c ≤ a + 1 := Int.ceil_le.mpr (by
    push_cast
    exact (Int.lt_floor_add_one x).le)
  rw [dauMilenkovicBound_def, dauMilenkovicZeroCount_def]
  change (if a = c then (m' : ℤ)
      else ⌊(L - (m' : ℝ) * q ^ (-c)) / (q ^ (-a) - q ^ (-c))⌋) * a +
    ((m' : ℤ) - if a = c then (m' : ℤ)
      else ⌊(L - (m' : ℝ) * q ^ (-c)) / (q ^ (-a) - q ^ (-c))⌋) * c ≤ S
  split_ifs with hac
  · rw [← hac]
    have hx_eq : x = (a : ℝ) := by
      have h1 : (a : ℝ) ≤ x := Int.floor_le x
      have h2 : x ≤ (c : ℝ) := Int.le_ceil x
      rw [← hac] at h2
      linarith
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
    have hL_eq : L = (m' : ℝ) * q ^ (-a) := by
      have hrpow : q ^ (a : ℝ) = (m' : ℝ) / L := by
        rw [← hx_eq]
        exact Real.rpow_logb hq0 hq1.ne' (div_pos hm'_pos hL0)
      rw [Real.rpow_intCast] at hrpow
      have hpow0 : q ^ a ≠ 0 := zpow_ne_zero a hq0.ne'
      rw [zpow_neg]
      field_simp [hL0.ne', hpow0] at hrpow ⊢
      linarith
    rw [hL_eq] at hlin_sum
    have hmul_nonneg : 0 ≤ ((S - (m' : ℤ) * a : ℤ) : ℝ) * (q ^ (-a) - q ^ (-(a + 1))) := by
      linarith
    have hcast_nonneg : (0 : ℝ) ≤ ((S - (m' : ℤ) * a : ℤ) : ℝ) :=
      nonneg_of_mul_nonneg_left hmul_nonneg hD_pos
    have hint_nonneg : 0 ≤ S - (m' : ℤ) * a := by exact_mod_cast hcast_nonneg
    have hgoal : (m' : ℤ) * a + ((m' : ℤ) - (m' : ℤ)) * a = (m' : ℤ) * a := by ring
    omega
  · have hc_eq : c = a + 1 := by omega
    rw [hc_eq]
    set n₀ : ℤ := ⌊(L - (m' : ℝ) * q ^ (-(a + 1))) / (q ^ (-a) - q ^ (-(a + 1)))⌋
    have hineq : (((m' : ℤ) * (a + 1) - S : ℤ) : ℝ) * (q ^ (-a) - q ^ (-(a + 1))) ≤
        L - (m' : ℝ) * q ^ (-(a + 1)) := by
      have hcast_eq : (((m' : ℤ) * (a + 1) - S : ℤ) : ℝ) =
          (m' : ℝ) - ((S - (m' : ℤ) * a : ℤ) : ℝ) := by
        push_cast
        ring
      rw [hcast_eq]
      linarith
    have hdiv : (((m' : ℤ) * (a + 1) - S : ℤ) : ℝ) ≤
        (L - (m' : ℝ) * q ^ (-(a + 1))) / (q ^ (-a) - q ^ (-(a + 1))) :=
      (le_div_iff₀ hD_pos).mpr hineq
    have hn₀ : (m' : ℤ) * (a + 1) - S ≤ n₀ := Int.le_floor.mpr hdiv
    have hgoal : n₀ * a + ((m' : ℤ) - n₀) * (a + 1) = (m' : ℤ) * (a + 1) - n₀ := by ring
    omega

/-- **Full Dau–Milenkovic lower bound for Reed–Solomon codes**: every $B$-linear repair evaluation
matrix for coordinate $j^* \in I$ of $\mathrm{RS}(\alpha, k')$ ($1 \le k' \le |I| - 1$) has repair
bandwidth $b \ge b_{\min}(|B|, |I| - 1, L(|K|, |I|, k'))$. -/
theorem dauMilenkovicBound_le_of_isLinearRepairEvalMatrix {B K ι κ : Type*}
    [Field B] [Fintype B] [Field K] [Fintype K] [Algebra B K]
    [Fintype ι] [DecidableEq ι]
    {α : ι → K} (hα : Function.Injective α)
    {k' : ℕ} (hk1 : 1 ≤ k') (hk2 : k' ≤ Fintype.card ι - 1)
    (jStar : ι) (M : Matrix ι κ K) (b : ℕ)
    (hM : IsLinearRepairEvalMatrix (reedSolomonCode α k') B jStar M b) :
    dauMilenkovicBound (Fintype.card B) (Fintype.card ι - 1)
      (dauMilenkovicL (Fintype.card K) (Fintype.card ι) k') ≤ (b : ℤ) := by
  have hqB : 2 ≤ Fintype.card B := Fintype.one_lt_card
  have hm' : 1 ≤ Fintype.card ι - 1 := by omega
  have hqK_pos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqK_ge1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have hnk_nonneg : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - (k' : ℝ) - 1 := by
    have : (k' : ℝ) + 1 ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast (by omega : k' + 1 ≤ Fintype.card ι)
    linarith
  have hn1_pos : (0 : ℝ) < (Fintype.card ι : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast (by omega : 2 ≤ Fintype.card ι)
    linarith
  have hL0 : 0 < dauMilenkovicL (Fintype.card K) (Fintype.card ι) k' := by
    rw [dauMilenkovicL_def]
    exact div_pos (by nlinarith) hqK_pos
  have hLm : dauMilenkovicL (Fintype.card K) (Fintype.card ι) k' ≤ ↑(Fintype.card ι - 1) := by
    rw [dauMilenkovicL_def, Nat.cast_sub (by omega : 1 ≤ Fintype.card ι), Nat.cast_one,
      div_le_iff₀ hqK_pos]
    have hk'0 : (0 : ℝ) ≤ (k' : ℝ) := Nat.cast_nonneg k'
    nlinarith
  let J := ↥(Finset.univ.erase jStar)
  have hJ : Fintype.card J = Fintype.card ι - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ jStar), Finset.card_univ]
  let f : J → ℤ := fun j ↦ (Module.finrank B (Submodule.span B (Set.range (M j.1))) : ℤ)
  have hsum_zpow :
      ∑ j : J, (Fintype.card B : ℝ) ^ (-f j) ≤
        dauMilenkovicL (Fintype.card K) (Fintype.card ι) k' := by
    have heq :
        ∑ j : J, (Fintype.card B : ℝ) ^ (-f j) =
          ∑ j ∈ Finset.univ.erase jStar,
            (Fintype.card B : ℝ) ^
              (-(Module.finrank B (Submodule.span B (Set.range (M j))) : ℤ)) :=
      Finset.sum_coe_sort (Finset.univ.erase jStar) fun j ↦
        (Fintype.card B : ℝ) ^
          (-(Module.finrank B (Submodule.span B (Set.range (M j))) : ℤ))
    rw [heq]
    exact sum_pow_neg_finrank_le_dauMilenkovicL hα hk1 hk2 jStar M b hM
  have hbound := dauMilenkovicBound_le_sum_of_sum_zpow_le hqB hm' hL0 hLm hJ f hsum_zpow
  have hsum_b : ∑ j : J, f j = (b : ℤ) := by
    have heq :
        ∑ j : J, f j =
          ((∑ j ∈ Finset.univ.erase jStar,
            Module.finrank B (Submodule.span B (Set.range (M j))) : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      exact Finset.sum_coe_sort (Finset.univ.erase jStar) fun j ↦
        (Module.finrank B (Submodule.span B (Set.range (M j))) : ℤ)
    rw [heq, (isLinearRepairEvalMatrix_iff.mp hM).2.2]
  exact hsum_b ▸ hbound

/-- **Exact evaluation in the subspace-polynomial parameter regime**: when $n = q_B^\ell$ and
$n = q_B^m + k'$ with $q_B \ge 2$, $k' \ge 1$, and $m \le \ell$, the Dau–Milenkovic lower bound
evaluates to $(n - 1)(\ell - m)$, matching subspace-polynomial trace repair. -/
theorem dauMilenkovicBound_eq_of_eq_pow {qB n k' ℓ m : ℕ} (hqB : 2 ≤ qB) (hk' : 1 ≤ k')
    (hm : m ≤ ℓ) (hn1 : n = qB ^ ℓ) (hn2 : n = qB ^ m + k') :
    dauMilenkovicBound qB (n - 1) (dauMilenkovicL n n k') =
      ((n - 1 : ℕ) : ℤ) * ((ℓ - m : ℕ) : ℤ) := by
  have hqB_pos : (0 : ℝ) < (qB : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqB_gt1 : (1 : ℝ) < (qB : ℝ) := by exact_mod_cast (by omega : 1 < qB)
  have hn_ge2 : 2 ≤ n := by
    have : 1 ≤ qB ^ m := Nat.one_le_pow m qB (by omega)
    omega
  have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
    linarith
  have hpow_m_pos : (0 : ℝ) < (qB : ℝ) ^ m := pow_pos hqB_pos m
  have hpow_lm_pos : (0 : ℝ) < (qB : ℝ) ^ (ℓ - m) := pow_pos hqB_pos (ℓ - m)
  have hn_sub_k' : (n : ℝ) - (k' : ℝ) = (qB : ℝ) ^ m := by
    have : (n : ℝ) = (qB : ℝ) ^ m + (k' : ℝ) := by exact_mod_cast hn2
    linarith
  have hn_eq_pow : (n : ℝ) = (qB : ℝ) ^ m * (qB : ℝ) ^ (ℓ - m) := by
    have hpow_nat : n = qB ^ m * qB ^ (ℓ - m) := by
      rw [← pow_add, Nat.add_sub_cancel' hm]
      exact hn1
    exact_mod_cast hpow_nat
  have hL_eq : dauMilenkovicL n n k' = ((n : ℝ) - 1) / (qB : ℝ) ^ (ℓ - m) := by
    rw [dauMilenkovicL_def]
    have hnum : ((n : ℝ) - 1) * ((n : ℝ) - (k' : ℝ) - 1) + ((n : ℝ) - 1) =
        ((n : ℝ) - 1) * ((n : ℝ) - (k' : ℝ)) := by ring
    rw [hnum, hn_sub_k', hn_eq_pow]
    field_simp [hpow_m_pos.ne', hpow_lm_pos.ne']
  have hratio : ((n - 1 : ℕ) : ℝ) / dauMilenkovicL n n k' =
      (qB : ℝ) ^ (((ℓ - m : ℕ) : ℤ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, hL_eq]
    have h1 : ((n : ℝ) - 1) / (((n : ℝ) - 1) / (qB : ℝ) ^ (ℓ - m)) = (qB : ℝ) ^ (ℓ - m) := by
      field_simp [hn_sub_pos.ne', hpow_lm_pos.ne']
    rw [h1, Real.rpow_intCast, zpow_natCast]
  have hlog : Real.logb (qB : ℝ) (((n - 1 : ℕ) : ℝ) / dauMilenkovicL n n k') =
      (((ℓ - m : ℕ) : ℤ) : ℝ) := by
    rw [hratio, Real.logb_rpow hqB_pos hqB_gt1.ne']
  have ha : dauMilenkovicFloorExp qB (n - 1) (dauMilenkovicL n n k') = ((ℓ - m : ℕ) : ℤ) := by
    rw [dauMilenkovicFloorExp_def, hlog, Int.floor_intCast]
  have hc : dauMilenkovicCeilExp qB (n - 1) (dauMilenkovicL n n k') = ((ℓ - m : ℕ) : ℤ) := by
    rw [dauMilenkovicCeilExp_def, hlog, Int.ceil_intCast]
  rw [dauMilenkovicBound_def, dauMilenkovicZeroCount_def, ha, hc]
  simp only [↓reduceIte]
  ring

end Bounds

/-! ### Concrete Witnesses -/

section ConcreteWitnesses

/-- The Dau–Milenkovic lower bound for $[4, 2]_{\mathbb{F}_4}$ over $\mathbb{F}_2$ evaluates to
$3$, proving optimality of bandwidth $3$. -/
theorem dauMilenkovicBound_galoisField_two_two :
    dauMilenkovicBound 2 3 (dauMilenkovicL 4 4 2) = 3 := by
  have h := dauMilenkovicBound_eq_of_eq_pow (qB := 2) (n := 4) (k' := 2) (ℓ := 2) (m := 1)
    (by omega) (by omega) (by omega) (by norm_num) (by norm_num)
  simpa using h

/-- Concrete non-integer exponent check ($a \neq c$ branch): for $q_B = 2$, $m' = 3$, and $L = 1$,
$\log_2(3) \in (1, 2)$ gives $a = 1$, $c = 2$, $n_0 = 1$, and $b_{\min} = 5$. -/
theorem dauMilenkovicBound_strict_ceil_floor :
    dauMilenkovicFloorExp 2 3 1 = 1 ∧
      dauMilenkovicCeilExp 2 3 1 = 2 ∧
      dauMilenkovicBound 2 3 1 = 5 := by
  have hlog_gt : (1 : ℝ) < Real.logb 2 3 := by
    have h1 : (1 : ℝ) = Real.logb 2 (2 ^ (1 : ℝ)) :=
      (Real.logb_rpow (by norm_num) (by norm_num)).symm
    rw [h1]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hlog_lt : Real.logb 2 3 < (2 : ℝ) := by
    have h2 : (2 : ℝ) = Real.logb 2 (2 ^ (2 : ℝ)) :=
      (Real.logb_rpow (by norm_num) (by norm_num)).symm
    conv_rhs => rw [h2]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have ha : dauMilenkovicFloorExp 2 3 1 = 1 := by
    rw [dauMilenkovicFloorExp_def, Int.floor_eq_iff]
    norm_num
    exact ⟨hlog_gt.le, hlog_lt⟩
  have hc : dauMilenkovicCeilExp 2 3 1 = 2 := by
    rw [dauMilenkovicCeilExp_def, Int.ceil_eq_iff]
    norm_num
    exact ⟨hlog_gt, hlog_lt.le⟩
  have hn0 : dauMilenkovicZeroCount 2 3 1 = 1 := by
    rw [dauMilenkovicZeroCount_def, ha, hc]
    norm_num
  refine ⟨ha, hc, ?_⟩
  rw [dauMilenkovicBound_def, ha, hc, hn0]
  norm_num

end ConcreteWitnesses

end InformationTheory
