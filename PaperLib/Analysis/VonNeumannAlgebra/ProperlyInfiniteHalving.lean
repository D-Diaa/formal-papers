module

public import PaperLib.Analysis.VonNeumannAlgebra.TypeClasses
public import PaperLib.Analysis.OperatorAlgebraClassification.FactorProjection
import PaperLib.Analysis.OperatorAlgebraClassification.AbelianCorner
import PaperLib.Analysis.OperatorAlgebraClassification.NormalTrace
import PaperLib.Analysis.OperatorAlgebraClassification.TypeIIInftyPartition.CantorBernstein
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Halving Lemma for Properly Infinite von Neumann Algebras

This file proves the Murray–von Neumann / Kadison–Ringrose halving lemma (Lemma 6.3.3) and
countable orthogonal splitting for properly infinite concrete von Neumann algebras on a complex
Hilbert space, using only standard Lean axioms.

## Main results

- `PaperLib.VonNeumannAlgebra.murrayVonNeumannEquiv_projSupFamily_of_equiv`: arbitrary indexed
  additivity of Murray–von Neumann equivalence across pairwise orthogonal projection families
  linked by an index equivalence.
- `PaperLib.VonNeumannAlgebra.exists_properlyInfinite_halving`: every properly infinite concrete
  von Neumann algebra admits orthogonal projections `e₁, e₂` with `e₁ + e₂ = 1` and `e₁ ~ e₂ ~ 1`.
- `PaperLib.VonNeumannAlgebra.exists_countable_orthog_equiv_one_of_isProperlyInfinite`: every
  properly infinite concrete von Neumann algebra admits a sequence `f : ℕ → M` of pairwise
  orthogonal projections with `projSupFamily f = 1` and `f n ~ 1` for every `n : ℕ`.

## References

- R. V. Kadison and J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras*, Vol. II,
  Academic Press / AMS, 1986/1997, Lemma 6.3.3.
-/

namespace PaperLib.VonNeumannAlgebra

open _root_.VonNeumannAlgebra

public section

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

private lemma isStarProjection_one : IsStarProjection (1 : M) :=
  ⟨by change (1 : M) * 1 = 1; exact one_mul 1, by change star (1 : M) = 1; exact star_one M⟩

private lemma projLe_one {p : M} : StarProjection.ProjLe p (1 : M) := by
  rw [StarProjection.projLe_iff, mul_one]

private lemma isStarProjection_add {p q : M} (hp : IsStarProjection p)
    (hq : IsStarProjection q) (h : p * q = 0) : IsStarProjection (p + q) := by
  have hqp : q * p = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hp hq h
  refine ⟨?_, ?_⟩
  · change (p + q) * (p + q) = p + q
    rw [mul_add, add_mul, add_mul, hp.isIdempotentElem.eq, hq.isIdempotentElem.eq, h, hqp,
      add_zero, zero_add]
  · change star (p + q) = p + q
    rw [star_add, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq]

private lemma projLe_add_left {p q : M} (hp : IsStarProjection p) (h : p * q = 0) :
    StarProjection.ProjLe p (p + q) := by
  rw [StarProjection.projLe_iff, mul_add, hp.isIdempotentElem.eq, h, add_zero]

private lemma projLe_add_right {p q : M} (hp : IsStarProjection p) (hq : IsStarProjection q)
    (h : p * q = 0) : StarProjection.ProjLe q (p + q) := by
  have hqp : q * p = 0 := StarProjection.mul_eq_zero_symm_of_isStarProjection hp hq h
  rw [StarProjection.projLe_iff, mul_add, hqp, hq.isIdempotentElem.eq, zero_add]

private lemma projLe_sub_self {p q : M} (hq : IsStarProjection q)
    (hpq : StarProjection.ProjLe p q) : StarProjection.ProjLe (q - p) q := by
  rw [StarProjection.projLe_iff, sub_mul, hq.isIdempotentElem.eq, hpq.mul_eq]

private lemma isCentralStarProjection_mul {z₁ z₂ : M}
    (hz₁ : StarProjection.IsCentralStarProjection z₁)
    (hz₂ : StarProjection.IsCentralStarProjection z₂) :
    StarProjection.IsCentralStarProjection (z₁ * z₂) := by
  rw [StarProjection.isCentralStarProjection_iff] at hz₁ hz₂ ⊢
  refine ⟨⟨?_, ?_⟩, fun x ↦ ?_⟩
  · change (z₁ * z₂) * (z₁ * z₂) = z₁ * z₂
    calc (z₁ * z₂) * (z₁ * z₂) = z₁ * (z₂ * z₁) * z₂ := by simp only [mul_assoc]
      _ = z₁ * (z₁ * z₂) * z₂ := by rw [hz₁.2 z₂]
      _ = (z₁ * z₁) * (z₂ * z₂) := by simp only [mul_assoc]
      _ = z₁ * z₂ := by rw [hz₁.1.isIdempotentElem.eq, hz₂.1.isIdempotentElem.eq]
  · change star (z₁ * z₂) = z₁ * z₂
    rw [star_mul, hz₁.1.isSelfAdjoint.star_eq, hz₂.1.isSelfAdjoint.star_eq, hz₁.2 z₂]
  · calc x * (z₁ * z₂) = (x * z₁) * z₂ := by rw [mul_assoc]
      _ = (z₁ * x) * z₂ := by rw [hz₁.2 x]
      _ = z₁ * (x * z₂) := by rw [mul_assoc]
      _ = z₁ * (z₂ * x) := by rw [hz₂.2 x]
      _ = (z₁ * z₂) * x := by rw [mul_assoc]

private lemma isCentralStarProjection_one_sub {z : M}
    (hz : StarProjection.IsCentralStarProjection z) :
    StarProjection.IsCentralStarProjection (1 - z) := by
  rw [StarProjection.isCentralStarProjection_iff] at hz ⊢
  exact ⟨hz.1.one_sub, fun x ↦ by rw [mul_sub, sub_mul, mul_one, one_mul, hz.2 x]⟩

private lemma projLe_mul_right_of_central {z p : M} (hp : IsStarProjection p) :
    StarProjection.ProjLe (z * p) p := by
  rw [StarProjection.projLe_iff, mul_assoc, hp.isIdempotentElem.eq]

private lemma projSupFamily_comp_equiv {ι κ : Type*} (e : ι ≃ κ) {q : κ → M}
    (hq : ∀ j, IsStarProjection (q j)) :
    projSupFamily (fun i ↦ q (e i)) = projSupFamily q := by
  refine StarProjection.ProjLe.antisymm (isStarProjection_projSupFamily _)
    (isStarProjection_projSupFamily _) ?_ ?_
  · exact projSupFamily_projLe (fun i ↦ hq (e i)) (isStarProjection_projSupFamily q)
      (fun i ↦ projLe_projSupFamily q hq (e i))
  · refine projSupFamily_projLe hq (isStarProjection_projSupFamily _) fun j ↦ ?_
    have h := projLe_projSupFamily (fun i ↦ q (e i)) (fun i ↦ hq (e i)) (e.symm j)
    simpa only [Equiv.apply_symm_apply] using h

private lemma isCentralStarProjection_projSupFamily {ι : Type*} {z : ι → M}
    (hz : ∀ i, StarProjection.IsCentralStarProjection (z i))
    (horth : ∀ i j, i ≠ j → z i * z j = 0) :
    StarProjection.IsCentralStarProjection (projSupFamily z) := by
  rw [StarProjection.isCentralStarProjection_iff]
  refine ⟨isStarProjection_projSupFamily z,
    fun x ↦ Subtype.ext <| ContinuousLinearMap.ext fun ξ ↦ ?_⟩
  have h1 : HasSum (fun i ↦ (z i).1 ξ) ((projSupFamily z).1 ξ) :=
    projSupFamily_hasSum_of_pairwise_mul_eq_zero z (fun i ↦ (hz i).isStarProjection) horth ξ
  have h2 : HasSum (fun i ↦ (z i).1 (x.1 ξ)) ((projSupFamily z).1 (x.1 ξ)) :=
    projSupFamily_hasSum_of_pairwise_mul_eq_zero z (fun i ↦ (hz i).isStarProjection) horth (x.1 ξ)
  have h1x : HasSum (fun i ↦ x.1 ((z i).1 ξ)) (x.1 ((projSupFamily z).1 ξ)) :=
    h1.map x.1.toLinearMap.toAddMonoidHom x.1.continuous
  have hfun : (fun i ↦ x.1 ((z i).1 ξ)) = (fun i ↦ (z i).1 (x.1 ξ)) := by
    ext i
    exact congrArg (fun a : M ↦ a.1 ξ) ((hz i).2 x)
  rw [hfun] at h1x
  exact h1x.unique h2

private lemma central_mul_projSupFamily {ι : Type*} {c : M}
    (hc : StarProjection.IsCentralStarProjection c) {p : ι → M}
    (hp : ∀ i, IsStarProjection (p i)) (horth : ∀ i j, i ≠ j → p i * p j = 0) :
    c * projSupFamily p = projSupFamily (fun i ↦ c * p i) := by
  have hcp : ∀ i, IsStarProjection (c * p i) := fun i ↦ hc.isStarProjection_mul (hp i)
  have hcp_orth : ∀ i j, i ≠ j → (c * p i) * (c * p j) = 0 := fun i j hij ↦ by
    calc (c * p i) * (c * p j) = c * (p i * c) * p j := by simp only [mul_assoc]
      _ = c * (c * p i) * p j := by rw [hc.2 (p i)]
      _ = (c * c) * (p i * p j) := by simp only [mul_assoc]
      _ = 0 := by rw [horth i j hij, mul_zero]
  apply Subtype.ext
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  have h1 : HasSum (fun i ↦ (p i).1 ξ) ((projSupFamily p).1 ξ) :=
    projSupFamily_hasSum_of_pairwise_mul_eq_zero p hp horth ξ
  have h1c : HasSum (fun i ↦ c.1 ((p i).1 ξ)) (c.1 ((projSupFamily p).1 ξ)) :=
    h1.map c.1.toLinearMap.toAddMonoidHom c.1.continuous
  have h2 : HasSum (fun i ↦ (c * p i).1 ξ) ((projSupFamily (fun i ↦ c * p i)).1 ξ) :=
    projSupFamily_hasSum_of_pairwise_mul_eq_zero (fun i ↦ c * p i) hcp hcp_orth ξ
  exact h1c.unique h2

private lemma projSupFamily_sum_eq_add {ι₁ ι₂ : Type*} {p : ι₁ ⊕ ι₂ → M}
    (hp : ∀ x, IsStarProjection (p x)) (horth : ∀ x y, x ≠ y → p x * p y = 0) :
    projSupFamily (fun i ↦ p (Sum.inl i)) * projSupFamily (fun j ↦ p (Sum.inr j)) = 0 ∧
      projSupFamily p =
        projSupFamily (fun i ↦ p (Sum.inl i)) + projSupFamily (fun j ↦ p (Sum.inr j)) := by
  let P₁ := projSupFamily (fun i ↦ p (Sum.inl i))
  let P₂ := projSupFamily (fun j ↦ p (Sum.inr j))
  have hP₁ : IsStarProjection P₁ := isStarProjection_projSupFamily _
  have hP₂ : IsStarProjection P₂ := isStarProjection_projSupFamily _
  have horth12 : P₁ * P₂ = 0 := by
    refine projSupFamily_mul_eq_zero (fun i ↦ hp (Sum.inl i)) hP₂ fun i ↦ ?_
    refine StarProjection.mul_eq_zero_symm_of_isStarProjection hP₂ (hp (Sum.inl i)) ?_
    exact projSupFamily_mul_eq_zero (fun j ↦ hp (Sum.inr j)) (hp (Sum.inl i))
      (fun j ↦ horth (Sum.inr j) (Sum.inl i) Sum.inr_ne_inl)
  have hadd : IsStarProjection (P₁ + P₂) := isStarProjection_add hP₁ hP₂ horth12
  refine ⟨horth12, StarProjection.ProjLe.antisymm (isStarProjection_projSupFamily p) hadd ?_ ?_⟩
  · refine projSupFamily_projLe hp hadd fun x ↦ ?_
    cases x with
    | inl i =>
      exact (projLe_projSupFamily (fun k ↦ p (Sum.inl k)) (fun k ↦ hp (Sum.inl k)) i).trans
        (projLe_add_left hP₁ horth12)
    | inr j =>
      exact (projLe_projSupFamily (fun k ↦ p (Sum.inr k)) (fun k ↦ hp (Sum.inr k)) j).trans
        (projLe_add_right hP₁ hP₂ horth12)
  · have h1le : StarProjection.ProjLe P₁ (projSupFamily p) :=
      projSupFamily_projLe (fun i ↦ hp (Sum.inl i)) (isStarProjection_projSupFamily p)
        (fun i ↦ projLe_projSupFamily p hp (Sum.inl i))
    have h2le : StarProjection.ProjLe P₂ (projSupFamily p) :=
      projSupFamily_projLe (fun j ↦ hp (Sum.inr j)) (isStarProjection_projSupFamily p)
        (fun j ↦ projLe_projSupFamily p hp (Sum.inr j))
    rw [StarProjection.projLe_iff, add_mul, h1le.mul_eq, h2le.mul_eq]

private lemma projSupFamily_add_eq {ι : Type*} {a b : ι → M}
    (ha : ∀ i, IsStarProjection (a i)) (hb : ∀ i, IsStarProjection (b i))
    (hab : ∀ i j, a i * b j = 0) :
    projSupFamily a * projSupFamily b = 0 ∧
      projSupFamily a + projSupFamily b = projSupFamily (fun i ↦ a i + b i) := by
  let A := projSupFamily a
  let B := projSupFamily b
  have hA : IsStarProjection A := isStarProjection_projSupFamily a
  have hB : IsStarProjection B := isStarProjection_projSupFamily b
  have hAB : A * B = 0 := by
    refine projSupFamily_mul_eq_zero ha hB fun i ↦ ?_
    refine StarProjection.mul_eq_zero_symm_of_isStarProjection hB (ha i) ?_
    exact projSupFamily_mul_eq_zero hb (ha i) fun j ↦
      StarProjection.mul_eq_zero_symm_of_isStarProjection (ha i) (hb j) (hab i j)
  have hadd_i : ∀ i, IsStarProjection (a i + b i) := fun i ↦
    isStarProjection_add (ha i) (hb i) (hab i i)
  have hAB_proj : IsStarProjection (A + B) := isStarProjection_add hA hB hAB
  refine ⟨hAB, StarProjection.ProjLe.antisymm hAB_proj (isStarProjection_projSupFamily _) ?_ ?_⟩
  · have hAle : StarProjection.ProjLe A (projSupFamily (fun i ↦ a i + b i)) :=
      projSupFamily_projLe ha (isStarProjection_projSupFamily _) fun i ↦
        (projLe_add_left (ha i) (hab i i)).trans (projLe_projSupFamily _ hadd_i i)
    have hBle : StarProjection.ProjLe B (projSupFamily (fun i ↦ a i + b i)) :=
      projSupFamily_projLe hb (isStarProjection_projSupFamily _) fun i ↦
        (projLe_add_right (ha i) (hb i) (hab i i)).trans (projLe_projSupFamily _ hadd_i i)
    rw [StarProjection.projLe_iff, add_mul, hAle.mul_eq, hBle.mul_eq]
  · refine projSupFamily_projLe hadd_i hAB_proj fun i ↦ ?_
    have hai : StarProjection.ProjLe (a i) (A + B) :=
      (projLe_projSupFamily a ha i).trans (projLe_add_left hA hAB)
    have hbi : StarProjection.ProjLe (b i) (A + B) :=
      (projLe_projSupFamily b hb i).trans (projLe_add_right hA hB hAB)
    rw [StarProjection.projLe_iff, add_mul, hai.mul_eq, hbi.mul_eq]

private lemma exists_equiv_sum_self {α : Type*} [Infinite α] : Nonempty (α ⊕ α ≃ α) := by
  rw [← Cardinal.eq, Cardinal.mk_sum, Cardinal.lift_id,
    Cardinal.add_eq_max (Cardinal.aleph0_le_mk α), max_self]

end Helpers

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M : VonNeumannAlgebra H}

/-- Arbitrary indexed additivity of Murray–von Neumann equivalence across pairwise orthogonal
families of `*`-projections linked by a bijection between index types. -/
theorem murrayVonNeumannEquiv_projSupFamily_of_equiv
    {ι κ : Type*} (e : ι ≃ κ) {p : ι → M} {q : κ → M}
    (hp : ∀ i, IsStarProjection (p i)) (hq : ∀ j, IsStarProjection (q j))
    (hp_orth : ∀ i₁ i₂, i₁ ≠ i₂ → p i₁ * p i₂ = 0)
    (hq_orth : ∀ j₁ j₂, j₁ ≠ j₂ → q j₁ * q j₂ = 0)
    (heq : ∀ i, StarProjection.MurrayVonNeumannEquiv (p i) (q (e i))) :
    StarProjection.MurrayVonNeumannEquiv (projSupFamily p) (projSupFamily q) := by
  let v : ι → M := fun i ↦ (heq i).normalizedWitness
  have hv_src : ∀ i, star (v i) * v i = p i :=
    fun i ↦ (heq i).star_normalizedWitness_mul_self (hp i) (hq (e i))
  have hv_rng : ∀ i, v i * star (v i) = q (e i) :=
    fun i ↦ (heq i).normalizedWitness_mul_star_self (hp i) (hq (e i))
  have hv_pi : ∀ i, TauCeti.IsPartialIsometry (v i) := fun i ↦
    isPartialIsometry_of_isStarProjection_star_mul_self (hv_src i ▸ hp i)
  have hv_orth : ∀ i₁ i₂, i₁ ≠ i₂ →
      (star (v i₁) * v i₁) * (star (v i₂) * v i₂) = 0 ∧
        (v i₁ * star (v i₁)) * (v i₂ * star (v i₂)) = 0 := fun i₁ i₂ hne ↦ by
    rw [hv_src i₁, hv_src i₂, hv_rng i₁, hv_rng i₂]
    exact ⟨hp_orth i₁ i₂ hne, hq_orth (e i₁) (e i₂) (fun h ↦ hne (e.injective h))⟩
  obtain ⟨W, -, -, hWsrc, hWrng⟩ := exists_sotSum_indexed_partialIsometry v hv_pi hv_orth
  refine ⟨W, ?_, ?_⟩
  · simpa only [hv_src] using hWsrc
  · have hqeq : projSupFamily (fun i ↦ q (e i)) = projSupFamily q :=
      projSupFamily_comp_equiv e hq
    simpa only [hv_rng, hqeq] using hWrng

/-- A nonzero central projection `z` can be halved in `M` if it decomposes as a sum of two
orthogonal projections each Murray–von Neumann equivalent to `z`. -/
private def CanHalve (z : M) : Prop :=
  ∃ e₁ e₂ : M,
    IsStarProjection e₁ ∧
    IsStarProjection e₂ ∧
    e₁ * e₂ = 0 ∧
    e₁ + e₂ = z ∧
    StarProjection.MurrayVonNeumannEquiv e₁ e₂ ∧
    StarProjection.MurrayVonNeumannEquiv e₁ z

/-- Local halving: every infinite central projection `z` dominates a nonzero central projection
`z₀` that admits a halving decomposition. -/
private lemma exists_nonzero_central_halving_le
    {z : M} (hz : StarProjection.IsCentralStarProjection z)
    (hinf : StarProjection.IsInfiniteProjection z) :
    ∃ z₀ : M,
      StarProjection.IsCentralStarProjection z₀ ∧
      z₀ ≠ 0 ∧
      StarProjection.ProjLe z₀ z ∧
      CanHalve z₀ := by
  obtain ⟨-, p₁, hp₁, hp₁z, hzp₁, hp₁ne⟩ := StarProjection.isInfiniteProjection_iff_exists.mp hinf
  let v : M := hzp₁.normalizedWitness
  have hv_src : star v * v = z := hzp₁.star_normalizedWitness_mul_self hz.isStarProjection hp₁
  have hv_rng : v * star v = p₁ := hzp₁.normalizedWitness_mul_star_self hz.isStarProjection hp₁
  let q : ℕ → M := Nat.rec (z - p₁) (fun _ x ↦ v * x * star v)
  have hq0_proj : IsStarProjection (q 0) := hp₁z.isStarProjection_sub hp₁ hz.isStarProjection
  have hq0_ne : q 0 ≠ 0 := fun h ↦ hp₁ne (sub_eq_zero.mp h).symm
  have hq0_le : StarProjection.ProjLe (q 0) z := projLe_sub_self hz.isStarProjection hp₁z
  have hq0_p₁ : q 0 * p₁ = 0 := hp₁z.sub_mul hp₁ hz.isStarProjection
  have hq_basic : ∀ n, IsStarProjection (q n) ∧ StarProjection.ProjLe (q n) z ∧
      StarProjection.MurrayVonNeumannEquiv (q n) (q 0) := by
    intro n
    induction n with
    | zero => exact ⟨hq0_proj, hq0_le, StarProjection.murrayVonNeumannEquiv_refl hq0_proj⟩
    | succ k ih =>
      have hk_src : StarProjection.ProjLe (q k) (star v * v) := hv_src.symm ▸ ih.2.1
      have hproj : IsStarProjection (q (k + 1)) := isStarProjection_conj_of_projLe ih.1 hk_src
      have hle_p₁ : StarProjection.ProjLe (q (k + 1)) p₁ := by
        have h := projLe_conj_mul_star_self (w := v) (r := q k) (hv_src.symm ▸ hz.isStarProjection)
        exact hv_rng ▸ h
      have heq_k : StarProjection.MurrayVonNeumannEquiv (q k) (q (k + 1)) :=
        murrayVonNeumannEquiv_conj_of_projLe ih.1 hk_src
      exact ⟨hproj, hle_p₁.trans hp₁z, heq_k.symm.trans hproj ih.1 hq0_proj ih.2.2⟩
  have hq_succ_le_p₁ : ∀ n, StarProjection.ProjLe (q (n + 1)) p₁ := fun n ↦ by
    have h := projLe_conj_mul_star_self (w := v) (r := q n) (hv_src.symm ▸ hz.isStarProjection)
    exact hv_rng ▸ h
  have hq_orth : ∀ m n, m ≠ n → q m * q n = 0 := by
    intro m
    induction m with
    | zero =>
      intro n hne
      cases n with
      | zero => exact absurd rfl hne
      | succ k =>
        have hmul : p₁ * q (k + 1) = q (k + 1) :=
          (hq_succ_le_p₁ k).mul_eq_right (hq_basic (k + 1)).1 hp₁
        calc q 0 * q (k + 1) = q 0 * (p₁ * q (k + 1)) := by rw [hmul]
          _ = (q 0 * p₁) * q (k + 1) := by rw [mul_assoc]
          _ = 0 := by rw [hq0_p₁, zero_mul]
    | succ k ih =>
      intro n hne
      cases n with
      | zero =>
        have h0k : q 0 * q (k + 1) = 0 := by
          have hmul : p₁ * q (k + 1) = q (k + 1) :=
            (hq_succ_le_p₁ k).mul_eq_right (hq_basic (k + 1)).1 hp₁
          calc q 0 * q (k + 1) = q 0 * (p₁ * q (k + 1)) := by rw [hmul]
            _ = (q 0 * p₁) * q (k + 1) := by rw [mul_assoc]
            _ = 0 := by rw [hq0_p₁, zero_mul]
        exact StarProjection.mul_eq_zero_symm_of_isStarProjection hq0_proj (hq_basic (k + 1)).1 h0k
      | succ l =>
        have hkl : k ≠ l := fun h ↦ hne (congrArg Nat.succ h)
        have hk_src : StarProjection.ProjLe (q k) (star v * v) := hv_src.symm ▸ (hq_basic k).2.1
        calc q (k + 1) * q (l + 1) = v * (q k * q l) * star v := conj_mul_conj_of_projLe hk_src
          _ = 0 := by rw [ih l hkl, mul_zero, zero_mul]
  have hq_inj : Function.Injective q := by
    intro m n hmn
    by_contra hne
    have h0 : q m = 0 := by
      calc q m = q m * q m := (hq_basic m).1.isIdempotentElem.eq.symm
        _ = q m * q n := by rw [hmn]
        _ = 0 := hq_orth m n hne
    have h0' : StarProjection.MurrayVonNeumannEquiv (q 0) 0 := h0 ▸ (hq_basic m).2.2.symm
    exact hq0_ne ((StarProjection.murrayVonNeumannEquiv_zero_right_iff hq0_proj).mp h0')
  -- Zorn's lemma on pairwise orthogonal families of projections ≤ z equivalent to q 0
  let P : Set (Set M) :=
    {S | Set.range q ⊆ S ∧
      (∀ a ∈ S, IsStarProjection a ∧ StarProjection.ProjLe a z ∧
        StarProjection.MurrayVonNeumannEquiv a (q 0)) ∧
      S.Pairwise fun a b ↦ a * b = 0}
  have hrange_mem : Set.range q ∈ P := by
    refine ⟨Set.Subset.rfl, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩; exact hq_basic n
    · rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
      exact hq_orth m n (fun h ↦ hne (congrArg q h))
  obtain ⟨S, hSP, hSmax⟩ := zorn_subset P fun c hc hch ↦ by
    refine ⟨Set.range q ∪ ⋃₀ c, ⟨Set.subset_union_left, ?_, ?_⟩,
      fun T hT ↦ (Set.subset_sUnion_of_mem hT).trans Set.subset_union_right⟩
    · rintro a (ha | ⟨T, hTc, haT⟩)
      · exact hrange_mem.2.1 a ha
      · exact (hc hTc).2.1 a haT
    · rintro a (ha | ⟨T₁, hT₁, ha₁⟩) b (hb | ⟨T₂, hT₂, hb₂⟩) hne
      · exact hrange_mem.2.2 ha hb hne
      · exact (hc hT₂).2.2 ((hc hT₂).1 ha) hb₂ hne
      · exact (hc hT₁).2.2 ha₁ ((hc hT₁).1 hb) hne
      · exact (hch.total hT₁ hT₂).elim
          (fun h ↦ (hc hT₂).2.2 (h ha₁) hb₂ hne)
          (fun h ↦ (hc hT₁).2.2 ha₁ (h hb₂) hne)
  have hS_inf : Infinite S :=
    Infinite.of_injective (fun n : ℕ ↦ (⟨q n, hSP.1 ⟨n, rfl⟩⟩ : S))
      (fun m n h ↦ hq_inj (congrArg Subtype.val h))
  let r : M := projSupFamily (fun a : S ↦ (a : M))
  have hr_proj : IsStarProjection r := isStarProjection_projSupFamily _
  have hr_le : StarProjection.ProjLe r z :=
    projSupFamily_projLe (fun a : S ↦ (hSP.2.1 a.1 a.2).1) hz.isStarProjection
      (fun a : S ↦ (hSP.2.1 a.1 a.2).2.1)
  let s : M := z - r
  have hs_proj : IsStarProjection s := hr_le.isStarProjection_sub hr_proj hz.isStarProjection
  have hs_le : StarProjection.ProjLe s z := projLe_sub_self hz.isStarProjection hr_le
  have hsr : s * r = 0 := hr_le.sub_mul hr_proj hz.isStarProjection
  have hrs : r * s = 0 := hr_le.mul_sub hr_proj
  have hsr_add : s + r = z := sub_add_cancel z r
  -- Generalized projection comparison between s and q 0
  obtain ⟨c, hc, hcs, hcq⟩ := generalized_projection_comparison M hs_proj hq0_proj
  have hcq0_ne : c * q 0 ≠ 0 := by
    intro hzero
    have h1cq0 : (1 - c) * q 0 = q 0 := by rw [sub_mul, one_mul, hzero, sub_zero]
    rw [h1cq0] at hcq
    obtain ⟨q', hq'_proj, hq'_le_cs, hq'_eq⟩ := StarProjection.murrayVonNeumannSubequiv_iff.mp hcq
    have hq'_le_s : StarProjection.ProjLe q' s :=
      hq'_le_cs.trans (projLe_mul_right_of_central hs_proj)
    have hq'_orth_S : ∀ a ∈ S, q' * a = 0 ∧ a * q' = 0 := fun a ha ↦ by
      have har : r * a = a :=
        (projLe_projSupFamily (fun x : S ↦ (x : M)) (fun x : S ↦ (hSP.2.1 x.1 x.2).1)
          ⟨a, ha⟩).mul_eq_right (hSP.2.1 a ha).1 hr_proj
      have h1 : q' * a = 0 := by
        calc q' * a = (q' * s) * (r * a) := by rw [hq'_le_s.mul_eq, har]
          _ = q' * (s * r) * a := by simp only [mul_assoc]
          _ = 0 := by rw [hsr, mul_zero, zero_mul]
      exact ⟨h1, StarProjection.mul_eq_zero_symm_of_isStarProjection hq'_proj (hSP.2.1 a ha).1 h1⟩
    have hq'_not_mem : q' ∉ S := by
      intro hmem
      have h0 : q' = 0 := by
        have hmul := (hq'_orth_S q' hmem).1
        rwa [hq'_proj.isIdempotentElem.eq] at hmul
      exact hq0_ne ((StarProjection.murrayVonNeumannEquiv_zero_right_iff hq0_proj).mp (h0 ▸ hq'_eq))
    have hins_mem : insert q' S ∈ P := by
      refine ⟨hSP.1.trans (Set.subset_insert q' S), ?_, ?_⟩
      · rintro a (rfl | ha)
        · exact ⟨hq'_proj, hq'_le_s.trans hs_le, hq'_eq.symm⟩
        · exact hSP.2.1 a ha
      · rintro a (rfl | ha) b (rfl | hb) hne
        · exact absurd rfl hne
        · exact (hq'_orth_S b hb).1
        · exact (hq'_orth_S a ha).2
        · exact hSP.2.2 ha hb hne
    exact hq'_not_mem (hSmax hins_mem (Set.subset_insert q' S) (Set.mem_insert q' S))
  -- Define nonzero central projection z₀ = c * z and split c * r into two halves
  let z₀ : M := c * z
  have hz₀ : StarProjection.IsCentralStarProjection z₀ := isCentralStarProjection_mul hc hz
  have hz₀_le : StarProjection.ProjLe z₀ z := projLe_mul_right_of_central hz.isStarProjection
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hcq0_ne <| by
    have hzq0 : z * q 0 = q 0 := hq0_le.mul_eq_right hq0_proj hz.isStarProjection
    calc c * q 0 = c * (z * q 0) := by rw [hzq0]
      _ = z₀ * q 0 := by rw [mul_assoc]
      _ = 0 := by rw [h, zero_mul]
  obtain ⟨e⟩ := exists_equiv_sum_self (α := S)
  let p_all : S → M := fun a ↦ c * (a : M)
  have hp_all_proj : ∀ a : S, IsStarProjection (p_all a) :=
    fun a ↦ hc.isStarProjection_mul (hSP.2.1 a.1 a.2).1
  have hp_all_orth : ∀ a b : S, a ≠ b → p_all a * p_all b = 0 := fun a b hab ↦ by
    have hne : (a : M) ≠ (b : M) := fun h ↦ hab (Subtype.ext h)
    calc (c * a.1) * (c * b.1) = c * (a.1 * c) * b.1 := by simp only [mul_assoc]
      _ = c * (c * a.1) * b.1 := by rw [hc.2 a.1]
      _ = (c * c) * (a.1 * b.1) := by simp only [mul_assoc]
      _ = 0 := by rw [hSP.2.2 a.2 b.2 hne, mul_zero]
  have hcr_eq : c * r = projSupFamily p_all :=
    central_mul_projSupFamily hc (fun a : S ↦ (hSP.2.1 a.1 a.2).1)
      (fun a b hab ↦ hSP.2.2 a.2 b.2 (fun h ↦ hab (Subtype.ext h)))
  have hcr_proj : IsStarProjection (c * r) := hc.isStarProjection_mul hr_proj
  have hcs_proj : IsStarProjection (c * s) := hc.isStarProjection_mul hs_proj
  let r₁ : M := projSupFamily (fun a : S ↦ p_all (e (Sum.inl a)))
  let r₂ : M := projSupFamily (fun a : S ↦ p_all (e (Sum.inr a)))
  have hr₁_proj : IsStarProjection r₁ := isStarProjection_projSupFamily _
  have hr₂_proj : IsStarProjection r₂ := isStarProjection_projSupFamily _
  have hpe_orth : ∀ x y : S ⊕ S, x ≠ y → p_all (e x) * p_all (e y) = 0 :=
    fun x y hxy ↦ hp_all_orth (e x) (e y) (fun h ↦ hxy (e.injective h))
  obtain ⟨hr12_orth, hsum_r⟩ :=
    projSupFamily_sum_eq_add (fun x : S ⊕ S ↦ hp_all_proj (e x)) hpe_orth
  have hr12_add : r₁ + r₂ = c * r := by
    rw [hcr_eq, ← projSupFamily_comp_equiv e hp_all_proj, hsum_r]
  have hp_all_equiv : ∀ a b : S, StarProjection.MurrayVonNeumannEquiv (p_all a) (p_all b) :=
    fun a b ↦ hc.murrayVonNeumannEquiv_mul <|
      (hSP.2.1 a.1 a.2).2.2.trans (hSP.2.1 a.1 a.2).1 hq0_proj (hSP.2.1 b.1 b.2).1
        (hSP.2.1 b.1 b.2).2.2.symm
  have hr₁_eq_cr : StarProjection.MurrayVonNeumannEquiv r₁ (c * r) := by
    rw [hcr_eq]
    exact murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl S)
      (fun a ↦ hp_all_proj (e (Sum.inl a))) hp_all_proj
      (fun a b hab ↦ hp_all_orth _ _ (fun h ↦ hab (Sum.inl.inj (e.injective h))))
      hp_all_orth (fun a ↦ hp_all_equiv (e (Sum.inl a)) a)
  have hr₂_eq_cr : StarProjection.MurrayVonNeumannEquiv r₂ (c * r) := by
    rw [hcr_eq]
    exact murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl S)
      (fun a ↦ hp_all_proj (e (Sum.inr a))) hp_all_proj
      (fun a b hab ↦ hp_all_orth _ _ (fun h ↦ hab (Sum.inr.inj (e.injective h))))
      hp_all_orth (fun a ↦ hp_all_equiv (e (Sum.inr a)) a)
  have hcs_cr_orth : (c * s) * (c * r) = 0 := by
    calc (c * s) * (c * r) = c * (s * c) * r := by simp only [mul_assoc]
      _ = c * (c * s) * r := by rw [hc.2 s]
      _ = (c * c) * (s * r) := by simp only [mul_assoc]
      _ = 0 := by rw [hsr, mul_zero]
  have hcs_r₁_orth : (c * s) * r₁ = 0 := by
    have hr₁_le : StarProjection.ProjLe r₁ (c * r) := hr12_add ▸ projLe_add_left hr₁_proj hr12_orth
    calc (c * s) * r₁ = (c * s) * ((c * r) * r₁) := by rw [hr₁_le.mul_eq_right hr₁_proj hcr_proj]
      _ = ((c * s) * (c * r)) * r₁ := by simp only [mul_assoc]
      _ = 0 := by rw [hcs_cr_orth, zero_mul]
  have hcs_r₂_orth : (c * s) * r₂ = 0 := by
    have hr₂_le : StarProjection.ProjLe r₂ (c * r) :=
      hr12_add ▸ projLe_add_right hr₁_proj hr₂_proj hr12_orth
    calc (c * s) * r₂ = (c * s) * ((c * r) * r₂) := by rw [hr₂_le.mul_eq_right hr₂_proj hcr_proj]
      _ = ((c * s) * (c * r)) * r₂ := by simp only [mul_assoc]
      _ = 0 := by rw [hcs_cr_orth, zero_mul]
  -- Show z₀ ≾ r₂ via Cantor–Bernstein
  let a₀ : S := ⟨q 0, hSP.1 ⟨0, rfl⟩⟩
  have hcs_sub_r₂ : StarProjection.MurrayVonNeumannSubequiv (c * s) r₂ := by
    have hq0_eq : StarProjection.MurrayVonNeumannEquiv (c * q 0) (p_all (e (Sum.inr a₀))) :=
      hp_all_equiv a₀ (e (Sum.inr a₀))
    have h1 : StarProjection.MurrayVonNeumannSubequiv (c * q 0) r₂ :=
      (hq0_eq.murrayVonNeumannSubequiv (hp_all_proj _)).trans (hp_all_proj a₀) (hp_all_proj _)
        ((projLe_projSupFamily (fun a : S ↦ p_all (e (Sum.inr a)))
          (fun a ↦ hp_all_proj (e (Sum.inr a))) a₀).murrayVonNeumannSubequiv (hp_all_proj _))
    exact hcs.trans hcs_proj (hc.isStarProjection_mul hq0_proj) h1
  have hr21_orth : r₂ * r₁ = 0 :=
    StarProjection.mul_eq_zero_symm_of_isStarProjection hr₁_proj hr₂_proj hr12_orth
  have hz₀_add : c * s + c * r = z₀ := by rw [← mul_add, hsr_add]
  have hz₀_sub_cr : StarProjection.MurrayVonNeumannSubequiv z₀ (c * r) := by
    have hsub := StarProjection.MurrayVonNeumannSubequiv.add hcs_proj hcr_proj hr₂_proj hr₁_proj
      hcs_cr_orth hr21_orth hcs_sub_r₂ (hr₁_eq_cr.symm.murrayVonNeumannSubequiv hr₁_proj)
    rw [hz₀_add, add_comm r₂ r₁, hr12_add] at hsub
    exact hsub
  have hz₀_sub_r₂ : StarProjection.MurrayVonNeumannSubequiv z₀ r₂ :=
    hz₀_sub_cr.trans hz₀.isStarProjection hcr_proj
      (hr₂_eq_cr.symm.murrayVonNeumannSubequiv hr₂_proj)
  -- Final halving e₁ = c * s + r₁, e₂ = r₂
  let e₁ : M := c * s + r₁
  let e₂ : M := r₂
  have he₁_proj : IsStarProjection e₁ := isStarProjection_add hcs_proj hr₁_proj hcs_r₁_orth
  have he₁₂_orth : e₁ * e₂ = 0 := by rw [add_mul, hcs_r₂_orth, hr12_orth, add_zero]
  have he₁₂_add : e₁ + e₂ = z₀ := by rw [add_assoc, hr12_add, hz₀_add]
  have he₂_le_z₀ : StarProjection.ProjLe e₂ z₀ :=
    he₁₂_add ▸ projLe_add_right he₁_proj hr₂_proj he₁₂_orth
  have he₂_eq_z₀ : StarProjection.MurrayVonNeumannEquiv e₂ z₀ :=
    murrayVonNeumannEquiv_of_subequiv_of_subequiv hr₂_proj hz₀.isStarProjection
      (he₂_le_z₀.murrayVonNeumannSubequiv hr₂_proj) hz₀_sub_r₂
  have he₁_le_z₀ : StarProjection.ProjLe e₁ z₀ := he₁₂_add ▸ projLe_add_left he₁_proj he₁₂_orth
  have hr₁_le_e₁ : StarProjection.ProjLe r₁ e₁ := projLe_add_right hcs_proj hr₁_proj hcs_r₁_orth
  have hz₀_eq_r₁ : StarProjection.MurrayVonNeumannEquiv z₀ r₁ :=
    he₂_eq_z₀.symm.trans hz₀.isStarProjection hr₂_proj hr₁_proj
      (hr₂_eq_cr.trans hr₂_proj hcr_proj hr₁_proj hr₁_eq_cr.symm)
  have hz₀_eq_e₁ : StarProjection.MurrayVonNeumannEquiv z₀ e₁ :=
    murrayVonNeumannEquiv_of_projLe_of_projLe hz₀.isStarProjection he₁_proj hr₁_proj
      hr₁_le_e₁ he₁_le_z₀ hz₀_eq_r₁
  have he₁_eq_e₂ : StarProjection.MurrayVonNeumannEquiv e₁ e₂ :=
    hz₀_eq_e₁.symm.trans he₁_proj hz₀.isStarProjection hr₂_proj he₂_eq_z₀.symm
  exact ⟨z₀, hz₀, hz₀_ne, hz₀_le, e₁, e₂, he₁_proj, hr₂_proj, he₁₂_orth, he₁₂_add,
    he₁_eq_e₂, hz₀_eq_e₁.symm⟩

/-- **Murray–von Neumann / Kadison–Ringrose halving lemma** (Lemma 6.3.3): every properly
infinite concrete von Neumann algebra admits orthogonal `*`-projections `e₁, e₂` with
`e₁ + e₂ = 1`, `e₁ ~ e₂`, and `e₁ ~ 1`. -/
theorem exists_properlyInfinite_halving (hM : M.IsProperlyInfinite) :
    ∃ e₁ e₂ : M,
      IsStarProjection e₁ ∧
      IsStarProjection e₂ ∧
      e₁ * e₂ = 0 ∧
      e₁ + e₂ = 1 ∧
      StarProjection.MurrayVonNeumannEquiv e₁ e₂ ∧
      StarProjection.MurrayVonNeumannEquiv e₁ 1 := by
  let Q : Set (Set M) :=
    {Z | (∀ z ∈ Z, StarProjection.IsCentralStarProjection z ∧ z ≠ 0 ∧ CanHalve z) ∧
      Z.Pairwise fun z₁ z₂ ↦ z₁ * z₂ = 0}
  obtain ⟨Z, hZQ, hZmax⟩ := zorn_subset Q fun c hc hch ↦
    ⟨⋃₀ c, ⟨fun z ⟨T, hTc, hzT⟩ ↦ (hc hTc).1 z hzT,
      fun z₁ ⟨T₁, hT₁, hz₁⟩ z₂ ⟨T₂, hT₂, hz₂⟩ hne ↦ (hch.total hT₁ hT₂).elim
        (fun h ↦ (hc hT₂).2 (h hz₁) hz₂ hne) (fun h ↦ (hc hT₁).2 hz₁ (h hz₂) hne)⟩,
      fun _ hT ↦ Set.subset_sUnion_of_mem hT⟩
  let z_tot : M := projSupFamily (fun z : Z ↦ (z : M))
  have hz_tot : StarProjection.IsCentralStarProjection z_tot :=
    isCentralStarProjection_projSupFamily (fun z : Z ↦ (hZQ.1 z.1 z.2).1)
      (fun z₁ z₂ hne ↦ hZQ.2 z₁.2 z₂.2 (fun h ↦ hne (Subtype.ext h)))
  have hz_tot_eq_one : z_tot = 1 := by
    by_contra hne1
    have hrem_ne : 1 - z_tot ≠ 0 := fun h ↦ hne1 (sub_eq_zero.mp h).symm
    have hrem_cent : StarProjection.IsCentralStarProjection (1 - z_tot) :=
      isCentralStarProjection_one_sub hz_tot
    have hrem_inf : StarProjection.IsInfiniteProjection (1 - z_tot) :=
      hM.isInfiniteProjection_of_central hrem_cent hrem_ne
    obtain ⟨z₀, hz₀, hz₀_ne, hz₀_le, hz₀_halve⟩ :=
      exists_nonzero_central_halving_le hrem_cent hrem_inf
    have hz₀_orth_Z : ∀ z ∈ Z, z₀ * z = 0 ∧ z * z₀ = 0 := fun z hzZ ↦ by
      have hz_le : StarProjection.ProjLe z z_tot :=
        projLe_projSupFamily (fun w : Z ↦ (w : M))
          (fun w : Z ↦ (hZQ.1 w.1 w.2).1.isStarProjection) ⟨z, hzZ⟩
      have hrem_z_tot : (1 - z_tot) * z_tot = 0 := by
        rw [sub_mul, one_mul, hz_tot.isStarProjection.isIdempotentElem.eq, sub_self]
      have h1 : z₀ * z = 0 := by
        calc z₀ * z = (z₀ * (1 - z_tot)) * (z_tot * z) := by
              rw [hz₀_le.mul_eq, hz_le.mul_eq_right (hZQ.1 z hzZ).1.isStarProjection
                hz_tot.isStarProjection]
          _ = z₀ * ((1 - z_tot) * z_tot) * z := by simp only [mul_assoc]
          _ = 0 := by rw [hrem_z_tot, mul_zero, zero_mul]
      exact ⟨h1, StarProjection.mul_eq_zero_symm_of_isStarProjection hz₀.isStarProjection
        (hZQ.1 z hzZ).1.isStarProjection h1⟩
    have hz₀_not_mem : z₀ ∉ Z := fun hmem ↦ by
      have h0 := (hz₀_orth_Z z₀ hmem).1
      rw [hz₀.isStarProjection.isIdempotentElem.eq] at h0
      exact hz₀_ne h0
    have hins : insert z₀ Z ∈ Q := by
      refine ⟨?_, ?_⟩
      · rintro z (rfl | hzZ)
        · exact ⟨hz₀, hz₀_ne, hz₀_halve⟩
        · exact hZQ.1 z hzZ
      · rintro z₁ (rfl | hz₁) z₂ (rfl | hz₂) hne
        · exact absurd rfl hne
        · exact (hz₀_orth_Z z₂ hz₂).1
        · exact (hz₀_orth_Z z₁ hz₁).2
        · exact hZQ.2 hz₁ hz₂ hne
    exact hz₀_not_mem (hZmax hins (Set.subset_insert z₀ Z) (Set.mem_insert z₀ Z))
  -- Glue the local halvings across Z
  choose e₁_z e₂_z he₁_z he₂_z h12_z hadd_z heq12_z heq1z_z using
    fun z : Z ↦ (hZQ.1 z.1 z.2).2.2
  have he₁_le : ∀ z : Z, StarProjection.ProjLe (e₁_z z) z.1 :=
    fun z ↦ hadd_z z ▸ projLe_add_left (he₁_z z) (h12_z z)
  have he₂_le : ∀ z : Z, StarProjection.ProjLe (e₂_z z) z.1 :=
    fun z ↦ hadd_z z ▸ projLe_add_right (he₁_z z) (he₂_z z) (h12_z z)
  have horth_of_le : ∀ {z w : Z} {a b : M}, z ≠ w →
      IsStarProjection a → IsStarProjection b →
      StarProjection.ProjLe a z.1 → StarProjection.ProjLe b w.1 → a * b = 0 := by
    intro z w a b hne ha hb haz hbw
    have hzw : z.1 * w.1 = 0 := hZQ.2 z.2 w.2 (fun h ↦ hne (Subtype.ext h))
    calc a * b = (a * z.1) * (w.1 * b) := by
          rw [haz.mul_eq, hbw.mul_eq_right hb (hZQ.1 w.1 w.2).1.isStarProjection]
      _ = a * (z.1 * w.1) * b := by simp only [mul_assoc]
      _ = 0 := by rw [hzw, mul_zero, zero_mul]
  have he₁_orth : ∀ z w : Z, z ≠ w → e₁_z z * e₁_z w = 0 :=
    fun z w hne ↦ horth_of_le hne (he₁_z z) (he₁_z w) (he₁_le z) (he₁_le w)
  have he₂_orth : ∀ z w : Z, z ≠ w → e₂_z z * e₂_z w = 0 :=
    fun z w hne ↦ horth_of_le hne (he₂_z z) (he₂_z w) (he₂_le z) (he₂_le w)
  have he12_all : ∀ z w : Z, e₁_z z * e₂_z w = 0 := fun z w ↦ by
    by_cases hzw : z = w
    · subst hzw; exact h12_z z
    · exact horth_of_le hzw (he₁_z z) (he₂_z w) (he₁_le z) (he₂_le w)
  let e₁ : M := projSupFamily e₁_z
  let e₂ : M := projSupFamily e₂_z
  obtain ⟨he12_orth, he12_sum⟩ := projSupFamily_add_eq he₁_z he₂_z he12_all
  have he12_one : e₁ + e₂ = 1 := by
    calc e₁ + e₂ = projSupFamily (fun z : Z ↦ e₁_z z + e₂_z z) := he12_sum
      _ = z_tot := by simp only [hadd_z]; rfl
      _ = 1 := hz_tot_eq_one
  have he₁_eq_e₂ : StarProjection.MurrayVonNeumannEquiv e₁ e₂ :=
    murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl Z) he₁_z he₂_z
      he₁_orth he₂_orth heq12_z
  have he₁_eq_one : StarProjection.MurrayVonNeumannEquiv e₁ 1 := by
    rw [← hz_tot_eq_one]
    exact murrayVonNeumannEquiv_projSupFamily_of_equiv (Equiv.refl Z) he₁_z
      (fun z : Z ↦ (hZQ.1 z.1 z.2).1.isStarProjection) he₁_orth
      (fun z w hne ↦ hZQ.2 z.2 w.2 (fun h ↦ hne (Subtype.ext h))) heq1z_z
  exact ⟨e₁, e₂, isStarProjection_projSupFamily e₁_z, isStarProjection_projSupFamily e₂_z,
    he12_orth, he12_one, he₁_eq_e₂, he₁_eq_one⟩

/-- Countable orthogonal splitting of the identity in a properly infinite concrete von Neumann
algebra: there exists a pairwise orthogonal sequence `f : ℕ → M` of `*`-projections with
`projSupFamily f = 1` and `f n ~ 1` for every `n : ℕ`. -/
theorem exists_countable_orthog_equiv_one_of_isProperlyInfinite
    (hM : M.IsProperlyInfinite) :
    ∃ f : ℕ → M,
      (∀ n, IsStarProjection (f n)) ∧
      (∀ m n, m ≠ n → f m * f n = 0) ∧
      projSupFamily f = 1 ∧
      (∀ n, StarProjection.MurrayVonNeumannEquiv (f n) 1) := by
  obtain ⟨e₁, e₂, he₁, he₂, he12, hadd, heq12, heq1⟩ := exists_properlyInfinite_halving hM
  have h1e₂ : StarProjection.MurrayVonNeumannEquiv 1 e₂ :=
    heq1.symm.trans isStarProjection_one he₁ he₂ heq12
  let w : M := h1e₂.normalizedWitness
  have hw_src : star w * w = 1 := h1e₂.star_normalizedWitness_mul_self isStarProjection_one he₂
  have hw_rng : w * star w = e₂ := h1e₂.normalizedWitness_mul_star_self isStarProjection_one he₂
  let g : ℕ → M := Nat.rec e₁ (fun _ x ↦ w * x * star w)
  have hg_basic : ∀ n, IsStarProjection (g n) ∧
      StarProjection.MurrayVonNeumannEquiv (g n) 1 := by
    intro n
    induction n with
    | zero => exact ⟨he₁, heq1⟩
    | succ k ih =>
      have hk_src : StarProjection.ProjLe (g k) (star w * w) := hw_src.symm ▸ projLe_one
      have hproj : IsStarProjection (g (k + 1)) := isStarProjection_conj_of_projLe ih.1 hk_src
      have heq_k : StarProjection.MurrayVonNeumannEquiv (g k) (g (k + 1)) :=
        murrayVonNeumannEquiv_conj_of_projLe ih.1 hk_src
      exact ⟨hproj, heq_k.symm.trans hproj ih.1 isStarProjection_one ih.2⟩
  have hg_succ_le_e₂ : ∀ n, StarProjection.ProjLe (g (n + 1)) e₂ := fun n ↦ by
    have h := projLe_conj_mul_star_self (w := w) (r := g n) (hw_src.symm ▸ isStarProjection_one)
    exact hw_rng ▸ h
  have hg_orth : ∀ m n, m ≠ n → g m * g n = 0 := by
    intro m
    induction m with
    | zero =>
      intro n hne
      cases n with
      | zero => exact absurd rfl hne
      | succ k =>
        have hmul : e₂ * g (k + 1) = g (k + 1) :=
          (hg_succ_le_e₂ k).mul_eq_right (hg_basic (k + 1)).1 he₂
        calc g 0 * g (k + 1) = e₁ * g (k + 1) := rfl
          _ = e₁ * (e₂ * g (k + 1)) := by rw [hmul]
          _ = (e₁ * e₂) * g (k + 1) := by rw [mul_assoc]
          _ = 0 := by rw [he12, zero_mul]
    | succ k ih =>
      intro n hne
      cases n with
      | zero =>
        have h0k : g 0 * g (k + 1) = 0 := by
          have hmul : e₂ * g (k + 1) = g (k + 1) :=
            (hg_succ_le_e₂ k).mul_eq_right (hg_basic (k + 1)).1 he₂
          calc g 0 * g (k + 1) = e₁ * g (k + 1) := rfl
            _ = e₁ * (e₂ * g (k + 1)) := by rw [hmul]
            _ = (e₁ * e₂) * g (k + 1) := by rw [mul_assoc]
            _ = 0 := by rw [he12, zero_mul]
        exact StarProjection.mul_eq_zero_symm_of_isStarProjection he₁ (hg_basic (k + 1)).1 h0k
      | succ l =>
        have hkl : k ≠ l := fun h ↦ hne (congrArg Nat.succ h)
        have hk_src : StarProjection.ProjLe (g k) (star w * w) := hw_src.symm ▸ projLe_one
        calc g (k + 1) * g (l + 1) = w * (g k * g l) * star w := conj_mul_conj_of_projLe hk_src
          _ = 0 := by rw [ih l hkl, mul_zero, zero_mul]
  let G : M := projSupFamily g
  have hG : IsStarProjection G := isStarProjection_projSupFamily g
  let rem : M := 1 - G
  have hrem : IsStarProjection rem := hG.one_sub
  have hg_rem : ∀ n, g n * rem = 0 := fun n ↦ by
    have hle : StarProjection.ProjLe (g n) G :=
      projLe_projSupFamily g (fun k ↦ (hg_basic k).1) n
    rw [mul_sub, mul_one, hle.mul_eq, sub_self]
  have hrem_g : ∀ n, rem * g n = 0 := fun n ↦
    StarProjection.mul_eq_zero_symm_of_isStarProjection (hg_basic n).1 hrem (hg_rem n)
  let f : ℕ → M
    | 0 => g 0 + rem
    | n + 1 => g (n + 1)
  have hf_proj : ∀ n, IsStarProjection (f n) := by
    intro n
    cases n with
    | zero => exact isStarProjection_add (hg_basic 0).1 hrem (hg_rem 0)
    | succ k => exact (hg_basic (k + 1)).1
  have hf_orth : ∀ m n, m ≠ n → f m * f n = 0 := by
    intro m n hne
    cases m with
    | zero =>
      cases n with
      | zero => exact absurd rfl hne
      | succ k =>
        change (g 0 + rem) * g (k + 1) = 0
        rw [add_mul, hg_orth 0 (k + 1) (Nat.zero_ne_add_one k), hrem_g (k + 1), add_zero]
    | succ k =>
      cases n with
      | zero =>
        change g (k + 1) * (g 0 + rem) = 0
        rw [mul_add, hg_orth (k + 1) 0 (Nat.succ_ne_zero k), hg_rem (k + 1), add_zero]
      | succ l => exact hg_orth (k + 1) (l + 1) hne
  have hf_sup : projSupFamily f = 1 := by
    have hf_ht := projSupFamily_eq_head_add_tail hf_proj hf_orth
    have hg_ht := projSupFamily_eq_head_add_tail (fun n ↦ (hg_basic n).1) hg_orth
    calc projSupFamily f = f 0 + projSupFamily (fun n ↦ f (n + 1)) := hf_ht
      _ = (g 0 + rem) + projSupFamily (fun n ↦ g (n + 1)) := rfl
      _ = rem + (g 0 + projSupFamily (fun n ↦ g (n + 1))) := by abel
      _ = (1 - G) + G := by rw [← hg_ht]
      _ = 1 := sub_add_cancel 1 G
  have hf_equiv : ∀ n, StarProjection.MurrayVonNeumannEquiv (f n) 1 := by
    intro n
    cases n with
    | zero =>
      have hg0_le : StarProjection.ProjLe (g 0) (f 0) := projLe_add_left (hg_basic 0).1 (hg_rem 0)
      exact (murrayVonNeumannEquiv_one_of_subequiv (hf_proj 0) (hg_basic 0).1 hg0_le
        (hg_basic 0).2.symm).symm
    | succ k => exact (hg_basic (k + 1)).2
  exact ⟨f, hf_proj, hf_orth, hf_sup, hf_equiv⟩

end MainTheorems

end

end PaperLib.VonNeumannAlgebra
