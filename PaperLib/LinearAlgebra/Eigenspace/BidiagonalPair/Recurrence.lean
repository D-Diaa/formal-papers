module

public import PaperLib.LinearAlgebra.Eigenspace.BidiagonalPair.Structure

/-!
# Eigenvalue Recurrence and Affine Reduction for Bidiagonal Pairs and Triples

Over an arbitrary field $K$ and an arbitrary $K$-vector space $V$ (without finite-dimensionality
hypotheses), the eigenvalue sequences of a bidiagonal pair satisfy the two-step inverse-ratio
recurrence
\[
  \frac{\theta_{i+2} - \theta_{i+1}}{\theta_{i+1} - \theta_i}
    = \frac{\theta'_{i+1} - \theta'_i}{\theta'_{i+2} - \theta'_{i+1}}
  \qquad (i + 2 \le d).
\]
Consequently, in any bidiagonal triple $(A, A', A'')$, the consecutive difference ratios satisfy
$T_i(\theta) = T_{d-2-i}(\theta') = T_i(\theta'') = T_{d-2-i}(\theta)$, so $1$-recurrence of
$\theta$ propagates automatically to $\theta'$ and $\theta''$. Combined with the affine
classification of injective $1$-recurrent scalar sequences and the canonical diagonalizable
endomorphism attached to a direct-sum decomposition, every $1$-recurrent bidiagonal pair or
bidiagonal triple over a characteristic-zero field is affine equivalent to a reduced bidiagonal
pair or reduced bidiagonal triple under standard Lean axioms.

## Main declarations

- `PaperLib.Module.End.IsBidiagonalPairOrdering.recurrence_mul_eq`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.recurrence_ratio_eq`,
  `PaperLib.Module.End.IsBidiagonalPairOrdering.isOneRecurrentSeq_iff`:
  two-step product and ratio recurrence for bidiagonal pair eigenvalues, and equivalence of
  $1$-recurrence between $\theta$ and $\theta'$.
- `PaperLib.Module.End.IsBidiagonalTripleOrdering.recurrence_ratio_eq`,
  `PaperLib.Module.End.IsBidiagonalTripleOrdering.isOneRecurrentSeq_of_left`:
  bidiagonal triple eigenvalue ratio identities and propagation of $1$-recurrence from $\theta$
  to $\theta'$ and $\theta''$.
- `PaperLib.Module.End.isOneRecurrentSeq_of_lt_two`,
  `PaperLib.Module.End.isOneRecurrentSeq_revReducedEigenval`,
  `PaperLib.Module.End.isAffineEquivSeq_of_isOneRecurrentSeq`,
  `PaperLib.Module.End.isAffineEquivSeq_of_lt_two`:
  affine equivalence of injective $1$-recurrent sequences and small-diameter sequences.
- `PaperLib.Module.End.endOfDecomposition`, `PaperLib.Module.End.endOfDecomposition_def`,
  `PaperLib.Module.End.endOfDecomposition_apply_mem`,
  `PaperLib.Module.End.endOfDecomposition_apply_coe`,
  `PaperLib.Module.End.eq_endOfDecomposition_of_apply_mem`,
  `PaperLib.Module.End.isEigenspaceOrdering_endOfDecomposition`,
  `PaperLib.Module.End.isAffineEquivSeq_iff_isAffineEquiv`:
  diagonalizable endomorphism constructed from a subspace decomposition and scalar sequence, and
  equivalence between sequence affine equivalence and operator affine equivalence.
- `PaperLib.Module.End.exists_isReducedBidiagonalPair_of_isOneRecurrentSeq`,
  `PaperLib.Module.End.exists_isReducedBidiagonalTriple_of_isOneRecurrentSeq`:
  affine reduction of $1$-recurrent bidiagonal pairs and triples over characteristic-zero fields.
- `PaperLib.Module.End.exists_bidiagonalPair_recurrence_fin_three`,
  `PaperLib.Module.End.not_isAffineEquivSeq_nonOneRecurrent_fin_three`:
  explicit $3 \times 3$ diameter-$2$ non-vacuity and sharpness witnesses over $\mathbb{Q}$.

## References

- D. Funk-Neubauer, Bidiagonal pairs, the Lie algebra $\mathfrak{sl}_2$, and the quantum group
  $U_q(\mathfrak{sl}_2)$, J. Algebra Appl. 12 (2013), no. 5, 1250207.
- D. Funk-Neubauer, Bidiagonal triples, Linear Algebra Appl. 521 (2017), 104--134.
-/

public section

namespace PaperLib.Module.End

open _root_.Module (End)
open _root_.Module.End

section EigenvalueRecurrence

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private lemma mapsTo_upperFiltration_of_isEigenspaceOrdering {X : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering X W θ) (k : ℤ) {u : V} (hu : u ∈ upperFiltration W k) :
    X u ∈ upperFiltration W k := by
  have hle : upperFiltration W k ≤ (upperFiltration W k).comap X := by
    conv_lhs => rw [upperFiltration_def]
    refine iSup₂_le fun j hj x hx ↦ ?_
    rw [Submodule.mem_comap, h.apply_mem hx]
    exact (upperFiltration W k).smul_mem (θ j) (le_upperFiltration W hj hx)
  exact hle hu

private lemma sub_smul_mem_upperFiltration_of_isEigenspaceOrdering {X : Module.End K V} {d : ℕ}
    {W : Fin (d + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    (h : IsEigenspaceOrdering X W θ) (k : ℤ) (c : K) {u : V}
    (hu : u ∈ upperFiltration W k) :
    (X - c • (1 : Module.End K V)) u ∈ upperFiltration W k := by
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  exact (upperFiltration W k).sub_mem (mapsTo_upperFiltration_of_isEigenspaceOrdering h k hu)
    ((upperFiltration W k).smul_mem c hu)

private lemma sub_smul_mem_upperFiltration_succ {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') (k : Fin (d + 1)) {x : V}
    (hx : x ∈ W k) :
    (A' - θ' k • (1 : Module.End K V)) x ∈ upperFiltration W ((k : ℤ) + 1) := by
  by_cases hk : (k : ℕ) < d
  · exact le_upperFiltration W (j := ⟨(k : ℕ) + 1, by omega⟩) (by simp)
      (h.sub_smul_mem_succ hk hx).1
  · have hkd : k = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by simp; omega)
    subst hkd
    rw [h.mem_succ_of_sub_smul_eq hx]
    exact Submodule.zero_mem _

private lemma eq_zero_of_add_eq_zero_of_mem_upperFiltration_succ {X : Module.End K V} {d : ℕ}
    {M : Fin (d + 1) → Submodule K V} {μ : Fin (d + 1) → K}
    (hM : IsEigenspaceOrdering X M μ) {k : Fin (d + 1)} {x u : V}
    (hx : x ∈ M k) (hu : u ∈ upperFiltration M ((k : ℤ) + 1)) (hsum : x + u = 0) :
    x = 0 := by
  have hxU : x ∈ upperFiltration M ((k : ℤ) + 1) := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact (upperFiltration M ((k : ℤ) + 1)).neg_mem hu
  exact Submodule.disjoint_def.mp (disjoint_iff.mpr (hM.inf_upperFiltration_succ k)) x hx hxU

private lemma exists_pow_two_lie_ne_zero {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') {i : ℕ} (hi : i + 2 ≤ d) :
    ∃ v ∈ W ⟨i, by omega⟩, ((A' * A - A * A') ^ 2) v ≠ 0 := by
  let C : Module.End K V := A' * A - A * A'
  let i₀ : Fin (d + 1) := ⟨i, by omega⟩
  let i₁ : Fin (d + 1) := ⟨i + 1, by omega⟩
  let i₂ : Fin (d + 1) := ⟨i + 2, by omega⟩
  by_cases h2 : 2 * (i + 1) ≤ d
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.1.2.2.1 i₀)
    refine ⟨v, hv, fun hC2 ↦ hv0 ?_⟩
    have hbij := h.2.2.2.2.1 i₀ (by simp [i₀]; omega)
    refine hbij.injOn hv (W i₀).zero_mem ?_
    change (C ^ (d - 2 * (i₀ : ℕ))) v = (C ^ (d - 2 * (i₀ : ℕ))) 0
    rw [map_zero, show d - 2 * (i₀ : ℕ) = (d - 2 * i - 2) + 2 by simp [i₀]; omega, pow_add,
      mul_apply_eq_comp, hC2, map_zero]
  · have hsurj₁ : Set.SurjOn (⇑C) (W i₁ : Set V) (W i₂ : Set V) :=
      h.surjOn_lie_of_le_two_mul (i := i₁) (by simp [i₁]; omega) (by simp [i₁]; omega)
    have hsurj₀ : Set.SurjOn (⇑C) (W i₀ : Set V) (W i₁ : Set V) := by
      by_cases h2' : d ≤ 2 * i
      · exact h.surjOn_lie_of_le_two_mul (i := i₀) (by simp [i₀]; omega) (by simp [i₀]; omega)
      · have hbij := (h.2.2.2.2.1 i₀ (by simp [i₀]; omega)).surjOn
        have hd1 : d - 2 * (i₀ : ℕ) = 1 := by simp [i₀]; omega
        have hidx : (⟨d - (i₀ : ℕ), by omega⟩ : Fin (d + 1)) = i₁ := by
          ext; simp [i₀, i₁]; omega
        rwa [hd1, pow_one, hidx] at hbij
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (h.1.2.2.1 i₂)
    obtain ⟨y, hy, rfl⟩ := hsurj₁ hz
    obtain ⟨v, hv, rfl⟩ := hsurj₀ hy
    refine ⟨v, hv, ?_⟩
    rwa [sq, mul_apply_eq_comp]

private lemma recurrence_mul_eq_same_diam {A A' : Module.End K V} {d : ℕ}
    {W W' : Fin (d + 1) → Submodule K V} {θ θ' : Fin (d + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') {i : ℕ} (hi : i + 2 ≤ d) :
    (θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩) *
      (θ' ⟨i + 2, by omega⟩ - θ' ⟨i + 1, by omega⟩) =
    (θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩) *
      (θ' ⟨i + 1, by omega⟩ - θ' ⟨i, by omega⟩) := by
  let i₀ : Fin (d + 1) := ⟨i, by omega⟩
  let i₁ : Fin (d + 1) := ⟨i + 1, by omega⟩
  let i₂ : Fin (d + 1) := ⟨i + 2, by omega⟩
  obtain ⟨v, hv, hC2v⟩ := exists_pow_two_lie_ne_zero h hi
  let v₁ : V := (A' - θ' i₀ • (1 : Module.End K V)) v
  have ⟨hv₁, hCv⟩ := h.sub_smul_mem_succ (i := i₀) (by simp [i₀]; omega) hv
  let v₂ : V := (A' - θ' i₁ • (1 : Module.End K V)) v₁
  have ⟨hv₂, hCv₁⟩ := h.sub_smul_mem_succ (i := i₁) (by simp [i₁]; omega) hv₁
  have hv₂_ne : v₂ ≠ 0 := by
    intro hv₂0
    apply hC2v
    rw [sq, mul_apply_eq_comp, hCv, map_smul, hCv₁]
    change (θ i₀ - θ i₁) • (θ i₁ - θ i₂) • v₂ = 0
    rw [hv₂0, smul_zero, smul_zero]
  let U₃ : Submodule K V := upperFiltration W' ((i₂ : ℤ) + 1)
  have hU₃_eq : upperFiltration W ((i₂ : ℤ) + 1) = U₃ := h.upperFiltration_eq ((i₂ : ℤ) + 1)
  have hv₂_not_U₃ : v₂ ∉ U₃ := fun hv₂U ↦ hv₂_ne <| Submodule.disjoint_def.mp
    (disjoint_iff.mpr (h.1.inf_upperFiltration_succ i₂)) v₂ hv₂ (hU₃_eq.symm ▸ hv₂U)
  have hvU'₀ : v ∈ upperFiltration W' (i₀ : ℤ) :=
    h.upperFiltration_eq (i₀ : ℤ) ▸ le_upperFiltration W le_rfl hv
  have hcast₀₁ : (i₀ : ℤ) + 1 = (i₁ : ℤ) := by simp [i₀, i₁]
  have hcast₁₂ : (i₁ : ℤ) + 1 = (i₂ : ℤ) := by simp [i₁, i₂]; omega
  rcases Submodule.mem_sup.mp (sup_upperFiltration_succ W' i₀ ▸ hvU'₀) with
    ⟨v'₀, hv'₀, r₁, hr₁, hv_eq₀⟩
  rw [hcast₀₁] at hr₁
  rcases Submodule.mem_sup.mp (sup_upperFiltration_succ W' i₁ ▸ hr₁) with
    ⟨v'₁, hv'₁, r₂, hr₂, hr₁_eq⟩
  rw [hcast₁₂] at hr₂
  rcases Submodule.mem_sup.mp (sup_upperFiltration_succ W' i₂ ▸ hr₂) with
    ⟨v'₂, hv'₂, u₀, hu₀, hr₂_eq⟩
  have hv_decomp : v = v'₀ + v'₁ + v'₂ + u₀ := by
    rw [← hv_eq₀, ← hr₁_eq, ← hr₂_eq]; abel
  let w₀ : V := (A - θ i₀ • (1 : Module.End K V)) v'₀
  have hw₀ : w₀ ∈ W' i₁ := (h.symm.sub_smul_mem_succ (i := i₀) (by simp [i₀]; omega) hv'₀).1
  let w₁ : V := (A - θ i₁ • (1 : Module.End K V)) v'₁
  have hw₁ : w₁ ∈ W' i₂ := (h.symm.sub_smul_mem_succ (i := i₁) (by simp [i₁]; omega) hv'₁).1
  let w₂ : V := (A - θ i₂ • (1 : Module.End K V)) v'₂
  have hw₂ : w₂ ∈ U₃ := sub_smul_mem_upperFiltration_succ h.symm i₂ hv'₂
  have hshiftA : ∀ (c μ : K) (x : V),
      (A - c • (1 : Module.End K V)) x = (A - μ • (1 : Module.End K V)) x + (μ - c) • x := by
    intro c μ x
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, sub_smul]
    abel
  have hAv0 : (A - θ i₀ • (1 : Module.End K V)) v = 0 := by
    have hv₀ : v ∈ W i₀ := hv
    simp [h.1.apply_mem hv₀]
  have hu₀A : (A - θ i₀ • (1 : Module.End K V)) u₀ ∈ U₃ :=
    hU₃_eq ▸ sub_smul_mem_upperFiltration_of_isEigenspaceOrdering h.1 ((i₂ : ℤ) + 1) (θ i₀)
      (hU₃_eq.symm ▸ hu₀)
  have hsumA₀ : (w₀ + (θ i₁ - θ i₀) • v'₁) +
      ((w₁ + (θ i₂ - θ i₀) • v'₂) + (w₂ + (A - θ i₀ • (1 : Module.End K V)) u₀)) = 0 := by
    have hexp : (A - θ i₀ • (1 : Module.End K V)) v =
        (w₀ + (θ i₁ - θ i₀) • v'₁) +
          ((w₁ + (θ i₂ - θ i₀) • v'₂) + (w₂ + (A - θ i₀ • (1 : Module.End K V)) u₀)) := by
      rw [hv_decomp, map_add, map_add, map_add, hshiftA (θ i₀) (θ i₁) v'₁,
        hshiftA (θ i₀) (θ i₂) v'₂]
      dsimp only [w₀, w₁, w₂]
      abel
    exact hexp.symm.trans hAv0
  have hx₂_mem : w₁ + (θ i₂ - θ i₀) • v'₂ ∈ W' i₂ :=
    (W' i₂).add_mem hw₁ ((W' i₂).smul_mem _ hv'₂)
  have hx₃_mem : w₂ + (A - θ i₀ • (1 : Module.End K V)) u₀ ∈ U₃ :=
    U₃.add_mem hw₂ hu₀A
  have hx₂₃_mem : (w₁ + (θ i₂ - θ i₀) • v'₂) +
      (w₂ + (A - θ i₀ • (1 : Module.End K V)) u₀) ∈ upperFiltration W' ((i₁ : ℤ) + 1) := by
    rw [hcast₁₂, ← sup_upperFiltration_succ W' i₂]
    exact Submodule.add_mem_sup hx₂_mem hx₃_mem
  have hx₁_zero : w₀ + (θ i₁ - θ i₀) • v'₁ = 0 :=
    eq_zero_of_add_eq_zero_of_mem_upperFiltration_succ h.2.1
      ((W' i₁).add_mem hw₀ ((W' i₁).smul_mem _ hv'₁)) hx₂₃_mem hsumA₀
  rw [hx₁_zero, zero_add] at hsumA₀
  have hx₂_zero : w₁ + (θ i₂ - θ i₀) • v'₂ = 0 :=
    eq_zero_of_add_eq_zero_of_mem_upperFiltration_succ h.2.1 hx₂_mem hx₃_mem hsumA₀
  have hw₁_eq : w₁ = (θ i₀ - θ i₂) • v'₂ := by
    rw [eq_neg_of_add_eq_zero_left hx₂_zero, ← neg_smul, neg_sub]
  let u₁ : V := (A' - θ' i₀ • (1 : Module.End K V)) u₀
  have hu₁ : u₁ ∈ U₃ :=
    sub_smul_mem_upperFiltration_of_isEigenspaceOrdering h.2.1 ((i₂ : ℤ) + 1) (θ' i₀) hu₀
  have hv₁_eq : v₁ = (θ' i₁ - θ' i₀) • v'₁ + (θ' i₂ - θ' i₀) • v'₂ + u₁ := by
    change (A' - θ' i₀ • (1 : Module.End K V)) v = _
    rw [hv_decomp, map_add, map_add, map_add]
    have h0 : (A' - θ' i₀ • (1 : Module.End K V)) v'₀ = 0 := by
      simp [h.2.1.apply_mem hv'₀]
    have h1 : (A' - θ' i₀ • (1 : Module.End K V)) v'₁ = (θ' i₁ - θ' i₀) • v'₁ := by
      simp [h.2.1.apply_mem hv'₁, sub_smul]
    have h2 : (A' - θ' i₀ • (1 : Module.End K V)) v'₂ = (θ' i₂ - θ' i₀) • v'₂ := by
      simp [h.2.1.apply_mem hv'₂, sub_smul]
    rw [h0, h1, h2, zero_add]
  let u₂ : V := (A' - θ' i₁ • (1 : Module.End K V)) u₁
  have hu₂ : u₂ ∈ U₃ :=
    sub_smul_mem_upperFiltration_of_isEigenspaceOrdering h.2.1 ((i₂ : ℤ) + 1) (θ' i₁) hu₁
  have hv₂_eq : v₂ = ((θ' i₂ - θ' i₁) * (θ' i₂ - θ' i₀)) • v'₂ + u₂ := by
    change (A' - θ' i₁ • (1 : Module.End K V)) v₁ = _
    rw [hv₁_eq, map_add, map_add, map_smul, map_smul]
    have h1 : (A' - θ' i₁ • (1 : Module.End K V)) v'₁ = 0 := by
      simp [h.2.1.apply_mem hv'₁]
    have h2 : (A' - θ' i₁ • (1 : Module.End K V)) v'₂ = (θ' i₂ - θ' i₁) • v'₂ := by
      simp [h.2.1.apply_mem hv'₂, sub_smul]
    rw [h1, h2, smul_zero, zero_add, smul_smul, mul_comm]
  have hv'₂_ne : v'₂ ≠ 0 := by
    intro hv'₂0
    rw [hv'₂0, smul_zero, zero_add] at hv₂_eq
    exact hv₂_not_U₃ (hv₂_eq ▸ hu₂)
  have hAv₁0 : (A - θ i₁ • (1 : Module.End K V)) v₁ = 0 := by
    have hv₁' : v₁ ∈ W i₁ := hv₁
    simp [h.1.apply_mem hv₁']
  have hu₁A : (A - θ i₁ • (1 : Module.End K V)) u₁ ∈ U₃ :=
    hU₃_eq ▸ sub_smul_mem_upperFiltration_of_isEigenspaceOrdering h.1 ((i₂ : ℤ) + 1) (θ i₁)
      (hU₃_eq.symm ▸ hu₁)
  let c : K := (θ' i₁ - θ' i₀) * (θ i₀ - θ i₂) + (θ' i₂ - θ' i₀) * (θ i₂ - θ i₁)
  have hsumA₁ : c • v'₂ + ((θ' i₂ - θ' i₀) • w₂ +
      (A - θ i₁ • (1 : Module.End K V)) u₁) = 0 := by
    have hexp : (A - θ i₁ • (1 : Module.End K V)) v₁ =
        c • v'₂ + ((θ' i₂ - θ' i₀) • w₂ + (A - θ i₁ • (1 : Module.End K V)) u₁) := by
      rw [hv₁_eq, map_add, map_add, map_smul, map_smul, hshiftA (θ i₁) (θ i₂) v'₂]
      change (θ' i₁ - θ' i₀) • w₁ + (θ' i₂ - θ' i₀) • (w₂ + (θ i₂ - θ i₁) • v'₂) +
        (A - θ i₁ • (1 : Module.End K V)) u₁ = _
      rw [hw₁_eq, smul_add, smul_smul, smul_smul]
      dsimp only [c]
      rw [add_smul]
      abel
    exact hexp.symm.trans hAv₁0
  have hc_smul : c • v'₂ = 0 :=
    eq_zero_of_add_eq_zero_of_mem_upperFiltration_succ h.2.1 ((W' i₂).smul_mem c hv'₂)
      (U₃.add_mem (U₃.smul_mem _ hw₂) hu₁A) hsumA₁
  have hc : c = 0 := (smul_eq_zero.mp hc_smul).resolve_right hv'₂_ne
  dsimp only [c, i₀, i₁, i₂] at hc
  linear_combination hc

/-- Multiplicative eigenvalue recurrence for a bidiagonal pair ordering: for every index `i`
with `i + 2 ≤ d`, consecutive eigenvalue differences of `θ` and `θ'` satisfy
`(θ (i + 2) - θ (i + 1)) * (θ' (i + 2) - θ' (i + 1)) = (θ (i + 1) - θ i) * (θ' (i + 1) - θ' i)`
without finite-dimensionality assumptions. -/
theorem IsBidiagonalPairOrdering.recurrence_mul_eq {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') {i : ℕ} (hi : i + 2 ≤ d) :
    (θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩) *
      (θ' ⟨i + 2, by have := h.diam_eq; omega⟩ - θ' ⟨i + 1, by have := h.diam_eq; omega⟩) =
    (θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩) *
      (θ' ⟨i + 1, by have := h.diam_eq; omega⟩ - θ' ⟨i, by have := h.diam_eq; omega⟩) := by
  obtain rfl := h.diam_eq
  exact recurrence_mul_eq_same_diam h hi

/-- Ratio form of the eigenvalue recurrence for a bidiagonal pair ordering: for every index `i`
with `i + 2 ≤ d`, `(θ (i + 2) - θ (i + 1)) / (θ (i + 1) - θ i)` equals the reciprocal ratio
`(θ' (i + 1) - θ' i) / (θ' (i + 2) - θ' (i + 1))`. -/
theorem IsBidiagonalPairOrdering.recurrence_ratio_eq {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') {i : ℕ} (hi : i + 2 ≤ d) :
    (θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩) /
      (θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩) =
    (θ' ⟨i + 1, by have := h.diam_eq; omega⟩ - θ' ⟨i, by have := h.diam_eq; omega⟩) /
      (θ' ⟨i + 2, by have := h.diam_eq; omega⟩ - θ' ⟨i + 1, by have := h.diam_eq; omega⟩) := by
  obtain rfl := h.diam_eq
  have hne₁ : θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (h.1.1.ne (by simp [Fin.ext_iff]))
  have hne₂ : θ' ⟨i + 2, by omega⟩ - θ' ⟨i + 1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (h.2.1.1.ne (by simp [Fin.ext_iff]))
  rw [div_eq_div_iff hne₁ hne₂, mul_comm (θ' _ - θ' _)]
  exact h.recurrence_mul_eq hi

/-- For a bidiagonal pair ordering, `θ` is `1`-recurrent if and only if `θ'` is `1`-recurrent. -/
theorem IsBidiagonalPairOrdering.isOneRecurrentSeq_iff {A A' : Module.End K V} {d D : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {θ : Fin (d + 1) → K} {θ' : Fin (D + 1) → K}
    (h : IsBidiagonalPairOrdering A A' W W' θ θ') :
    IsOneRecurrentSeq θ ↔ IsOneRecurrentSeq θ' := by
  obtain rfl := h.diam_eq
  have haux : ∀ {B B' : Module.End K V} {U U' : Fin (d + 1) → Submodule K V}
      {σ σ' : Fin (d + 1) → K}, IsBidiagonalPairOrdering B B' U U' σ σ' →
      IsOneRecurrentSeq σ → IsOneRecurrentSeq σ' := by
    intro B B' U U' σ σ' hord hσ
    rw [isOneRecurrentSeq_iff_div_eq_one hord.2.1.1]
    rw [isOneRecurrentSeq_iff_div_eq_one hord.1.1] at hσ
    intro i hi
    have hrat := hord.recurrence_ratio_eq hi
    rw [hσ i hi] at hrat
    have hne : σ' ⟨i + 2, by omega⟩ - σ' ⟨i + 1, by omega⟩ ≠ 0 :=
      sub_ne_zero.mpr (hord.2.1.1.ne (by simp [Fin.ext_iff]))
    have heq : σ' ⟨i + 2, by omega⟩ - σ' ⟨i + 1, by omega⟩ =
        σ' ⟨i + 1, by omega⟩ - σ' ⟨i, by omega⟩ :=
      ((div_eq_one_iff_eq hne).mp hrat.symm).symm
    exact (div_eq_one_iff_eq (sub_ne_zero.mpr (hord.2.1.1.ne (by simp [Fin.ext_iff])))).mpr heq
  exact ⟨haux h, haux h.symm⟩

private lemma triple_recurrence_ratio_first {A A' A'' : Module.End K V} {d : ℕ}
    {W W' W'' : Fin (d + 1) → Submodule K V} {θ θ' θ'' : Fin (d + 1) → K}
    (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'') {i : ℕ} (hi : i + 2 ≤ d) :
    (θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩) /
      (θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩) =
    (θ' ⟨d - i, by omega⟩ - θ' ⟨d - i - 1, by omega⟩) /
      (θ' ⟨d - i - 1, by omega⟩ - θ' ⟨d - i - 2, by omega⟩) := by
  have hrat := h.toPair₁₂.recurrence_ratio_eq hi
  have hrev₀ : Fin.rev (⟨i, by omega⟩ : Fin (d + 1)) = ⟨d - i, by omega⟩ := by
    ext; simp [Fin.val_rev]
  have hrev₁ : Fin.rev (⟨i + 1, by omega⟩ : Fin (d + 1)) = ⟨d - i - 1, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  have hrev₂ : Fin.rev (⟨i + 2, by omega⟩ : Fin (d + 1)) = ⟨d - i - 2, by omega⟩ := by
    ext; simp [Fin.val_rev]; omega
  rw [hrev₀, hrev₁, hrev₂] at hrat
  rw [hrat, ← neg_sub (θ' ⟨d - i, by omega⟩) (θ' ⟨d - i - 1, by omega⟩),
    ← neg_sub (θ' ⟨d - i - 1, by omega⟩) (θ' ⟨d - i - 2, by omega⟩), neg_div_neg_eq]

/-- Eigenvalue ratio identities for a bidiagonal triple ordering: for every `i` with
`i + 2 ≤ d`, the consecutive difference ratio `(θ (i + 2) - θ (i + 1)) / (θ (i + 1) - θ i)`
equals `(θ' (d - i) - θ' (d - i - 1)) / (θ' (d - i - 1) - θ' (d - i - 2))`,
`(θ'' (i + 2) - θ'' (i + 1)) / (θ'' (i + 1) - θ'' i)`, and the reflected ratio
`(θ (d - i) - θ (d - i - 1)) / (θ (d - i - 1) - θ (d - i - 2))`. -/
theorem IsBidiagonalTripleOrdering.recurrence_ratio_eq {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    {θ' : Fin (D + 1) → K} {θ'' : Fin (δ + 1) → K}
    (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'') {i : ℕ} (hi : i + 2 ≤ d) :
    (θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩) /
        (θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩) =
      (θ' ⟨d - i, by have := h.diam_eq.1; omega⟩ -
          θ' ⟨d - i - 1, by have := h.diam_eq.1; omega⟩) /
        (θ' ⟨d - i - 1, by have := h.diam_eq.1; omega⟩ -
          θ' ⟨d - i - 2, by have := h.diam_eq.1; omega⟩) ∧
    (θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩) /
        (θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩) =
      (θ'' ⟨i + 2, by have := h.diam_eq; omega⟩ -
          θ'' ⟨i + 1, by have := h.diam_eq; omega⟩) /
        (θ'' ⟨i + 1, by have := h.diam_eq; omega⟩ -
          θ'' ⟨i, by have := h.diam_eq; omega⟩) ∧
    (θ ⟨i + 2, by omega⟩ - θ ⟨i + 1, by omega⟩) /
        (θ ⟨i + 1, by omega⟩ - θ ⟨i, by omega⟩) =
      (θ ⟨d - i, by omega⟩ - θ ⟨d - i - 1, by omega⟩) /
        (θ ⟨d - i - 1, by omega⟩ - θ ⟨d - i - 2, by omega⟩) := by
  obtain ⟨rfl, rfl⟩ := h.diam_eq
  have h1 := triple_recurrence_ratio_first h hi
  have hj : (d - i - 2) + 2 ≤ d := by omega
  have h2_raw := triple_recurrence_ratio_first h.cycle (i := d - i - 2) hj
  have idx₀ : (⟨d - (d - i - 2), by omega⟩ : Fin (d + 1)) = ⟨i + 2, by omega⟩ := by ext; simp; omega
  have idx₁ : (⟨d - (d - i - 2) - 1, by omega⟩ : Fin (d + 1)) = ⟨i + 1, by omega⟩ := by
    ext; simp; omega
  have idx₂ : (⟨d - (d - i - 2) - 2, by omega⟩ : Fin (d + 1)) = ⟨i, by omega⟩ := by ext; simp; omega
  have jdx₀ : (⟨(d - i - 2) + 2, by omega⟩ : Fin (d + 1)) = ⟨d - i, by omega⟩ := by ext; simp; omega
  have jdx₁ : (⟨(d - i - 2) + 1, by omega⟩ : Fin (d + 1)) = ⟨d - i - 1, by omega⟩ := by
    ext; simp; omega
  rw [jdx₀, jdx₁, idx₀, idx₁, idx₂] at h2_raw
  have h2 := h1.trans h2_raw
  have h3 := h2.trans (triple_recurrence_ratio_first h.cycle.cycle hi)
  exact ⟨h1, h2, h3⟩

/-- In any bidiagonal triple ordering, if the first eigenvalue sequence `θ` is `1`-recurrent,
then both `θ'` and `θ''` are also `1`-recurrent. -/
theorem IsBidiagonalTripleOrdering.isOneRecurrentSeq_of_left
    {A A' A'' : Module.End K V} {d D δ : ℕ}
    {W : Fin (d + 1) → Submodule K V} {W' : Fin (D + 1) → Submodule K V}
    {W'' : Fin (δ + 1) → Submodule K V} {θ : Fin (d + 1) → K}
    {θ' : Fin (D + 1) → K} {θ'' : Fin (δ + 1) → K}
    (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'')
    (hθ : IsOneRecurrentSeq θ) :
    IsOneRecurrentSeq θ' ∧ IsOneRecurrentSeq θ'' := by
  obtain ⟨rfl, rfl⟩ := h.diam_eq
  rw [isOneRecurrentSeq_iff_div_eq_one h.1.1] at hθ
  refine ⟨(isOneRecurrentSeq_iff_div_eq_one h.2.1.1).mpr fun j hj ↦ ?_,
    (isOneRecurrentSeq_iff_div_eq_one h.2.2.1.1).mpr fun i hi ↦ ?_⟩
  · have hi : (d - j - 2) + 2 ≤ d := by omega
    have h1 := (h.recurrence_ratio_eq (i := d - j - 2) hi).1
    have idx₀ : (⟨d - (d - j - 2), by omega⟩ : Fin (d + 1)) = ⟨j + 2, by omega⟩ := by
      ext; simp; omega
    have idx₁ : (⟨d - (d - j - 2) - 1, by omega⟩ : Fin (d + 1)) = ⟨j + 1, by omega⟩ := by
      ext; simp; omega
    have idx₂ : (⟨d - (d - j - 2) - 2, by omega⟩ : Fin (d + 1)) = ⟨j, by omega⟩ := by
      ext; simp; omega
    rw [idx₀, idx₁, idx₂, hθ (d - j - 2) hi] at h1
    exact h1.symm
  · exact ((h.recurrence_ratio_eq hi).2.1).symm.trans (hθ i hi)

end EigenvalueRecurrence

section AffineEquivSequencesAndOperators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Every scalar sequence of diameter `d < 2` is vacuously `1`-recurrent. -/
theorem isOneRecurrentSeq_of_lt_two {d : ℕ} (hd : d < 2) {θ : Fin (d + 1) → K} :
    IsOneRecurrentSeq θ := by
  rw [isOneRecurrentSeq_def]
  intro i hi
  omega

/-- The reversed reduced eigenvalue sequence `revReducedEigenval d` is `1`-recurrent. -/
theorem isOneRecurrentSeq_revReducedEigenval (d : ℕ) :
    IsOneRecurrentSeq (revReducedEigenval (R := K) d) := by
  rw [isOneRecurrentSeq_def]
  intro i hi
  simp only [revReducedEigenval_def, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  ring

private lemma sub_succ_eq_of_isOneRecurrentSeq {d : ℕ} {σ : Fin (d + 1) → K}
    (hσ : IsOneRecurrentSeq σ) (k : ℕ) (hk : k + 1 ≤ d) :
    σ ⟨k + 1, by omega⟩ - σ ⟨k, by omega⟩ = σ ⟨1, by omega⟩ - σ ⟨0, by omega⟩ := by
  induction k with
  | zero => rfl
  | succ k ih => exact ((isOneRecurrentSeq_def σ).mp hσ k hk).trans (ih (by omega))

private lemma apply_eq_add_mul_sub_of_isOneRecurrentSeq {d : ℕ} {σ : Fin (d + 1) → K}
    (hσ : IsOneRecurrentSeq σ) (hd : 1 ≤ d) (k : ℕ) (hk : k ≤ d) :
    σ ⟨k, Nat.lt_succ_of_le hk⟩ =
      σ ⟨0, by omega⟩ + (k : K) * (σ ⟨1, by omega⟩ - σ ⟨0, by omega⟩) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := sub_succ_eq_of_isOneRecurrentSeq hσ k hk
    have hprev := ih (by omega)
    push_cast
    linear_combination hstep + hprev

/-- Any two injective `1`-recurrent scalar sequences `σ, τ : Fin (d + 1) → K` are affine
equivalent (for arbitrary `d : ℕ`). -/
theorem isAffineEquivSeq_of_isOneRecurrentSeq {d : ℕ} {σ τ : Fin (d + 1) → K}
    (hσ_inj : Function.Injective σ) (hτ_inj : Function.Injective τ)
    (hσ : IsOneRecurrentSeq σ) (hτ : IsOneRecurrentSeq τ) :
    IsAffineEquivSeq σ τ := by
  rw [isAffineEquivSeq_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨1, σ 0 - τ 0, one_ne_zero, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Fin.ext (by omega)
    ring
  · let δσ : K := σ ⟨1, by omega⟩ - σ ⟨0, by omega⟩
    let δτ : K := τ ⟨1, by omega⟩ - τ ⟨0, by omega⟩
    have hδσ : δσ ≠ 0 := sub_ne_zero.mpr (hσ_inj.ne (by simp [Fin.ext_iff]))
    have hδτ : δτ ≠ 0 := sub_ne_zero.mpr (hτ_inj.ne (by simp [Fin.ext_iff]))
    refine ⟨δσ / δτ, σ ⟨0, by omega⟩ - (δσ / δτ) * τ ⟨0, by omega⟩, div_ne_zero hδσ hδτ,
      fun i ↦ ?_⟩
    have hiσ := apply_eq_add_mul_sub_of_isOneRecurrentSeq hσ hd i.1 (Nat.le_of_lt_succ i.2)
    have hiτ := apply_eq_add_mul_sub_of_isOneRecurrentSeq hτ hd i.1 (Nat.le_of_lt_succ i.2)
    change σ ⟨i.1, i.2⟩ = _
    rw [hiσ, show τ i = τ ⟨i.1, i.2⟩ from rfl, hiτ]
    have hrδ : (δσ / δτ) * δτ = δσ := div_mul_cancel₀ δσ hδτ
    dsimp only [δσ, δτ] at hrδ ⊢
    linear_combination -(i.1 : K) * hrδ

/-- Any two injective scalar sequences `σ, τ : Fin (d + 1) → K` of diameter `d < 2` are affine
equivalent. -/
theorem isAffineEquivSeq_of_lt_two {d : ℕ} (hd : d < 2) {σ τ : Fin (d + 1) → K}
    (hσ_inj : Function.Injective σ) (hτ_inj : Function.Injective τ) :
    IsAffineEquivSeq σ τ :=
  isAffineEquivSeq_of_isOneRecurrentSeq hσ_inj hτ_inj
    (isOneRecurrentSeq_of_lt_two hd) (isOneRecurrentSeq_of_lt_two hd)

/-- Canonical `K`-linear endomorphism acting as scalar multiplication by `σ i` on each summand
`U i` of a direct-sum decomposition `U : Fin (d + 1) → Submodule K V`. -/
noncomputable def endOfDecomposition {d : ℕ} {U : Fin (d + 1) → Submodule K V}
    (hU : IsDecomposition U) (σ : Fin (d + 1) → K) : Module.End K V :=
  (DirectSum.toModule K (Fin (d + 1)) V fun i ↦ σ i • (U i).subtype).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU.isInternal).symm.toLinearMap

/-- Definitional expansion of `PaperLib.Module.End.endOfDecomposition`. -/
theorem endOfDecomposition_def {d : ℕ} {U : Fin (d + 1) → Submodule K V}
    (hU : IsDecomposition U) (σ : Fin (d + 1) → K) :
    endOfDecomposition hU σ =
      (DirectSum.toModule K (Fin (d + 1)) V fun i ↦ σ i • (U i).subtype).comp
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU.isInternal).symm.toLinearMap := by
  rfl

/-- `PaperLib.Module.End.endOfDecomposition hU σ` acts on `v ∈ U i` as scalar multiplication
by `σ i`. -/
theorem endOfDecomposition_apply_mem {d : ℕ} {U : Fin (d + 1) → Submodule K V}
    (hU : IsDecomposition U) (σ : Fin (d + 1) → K) {i : Fin (d + 1)} {v : V}
    (hv : v ∈ U i) :
    endOfDecomposition hU σ v = σ i • v := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap U) hU.isInternal
  have he : e (DirectSum.lof K (Fin (d + 1)) (fun j ↦ ↥(U j)) i ⟨v, hv⟩) = v :=
    DirectSum.coeLinearMap_of U i ⟨v, hv⟩
  have hsymm : e.symm v = DirectSum.lof K (Fin (d + 1)) (fun j ↦ ↥(U j)) i ⟨v, hv⟩ :=
    e.symm_apply_eq.mpr he.symm
  rw [endOfDecomposition_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm,
    DirectSum.toModule_lof, LinearMap.smul_apply, Submodule.coe_subtype]

/-- `PaperLib.Module.End.endOfDecomposition hU σ` acts on a coerced summand element
`(x : ↥(U i))` as scalar multiplication by `σ i`. -/
@[simp, grind =]
theorem endOfDecomposition_apply_coe {d : ℕ} {U : Fin (d + 1) → Submodule K V}
    (hU : IsDecomposition U) (σ : Fin (d + 1) → K) {i : Fin (d + 1)} (x : ↥(U i)) :
    endOfDecomposition hU σ (x : V) = σ i • (x : V) :=
  endOfDecomposition_apply_mem hU σ x.2

/-- Any endomorphism `X` acting by `σ i` on each piece `U i` of a decomposition `hU` equals
`endOfDecomposition hU σ`. -/
theorem eq_endOfDecomposition_of_apply_mem {X : Module.End K V} {d : ℕ}
    {U : Fin (d + 1) → Submodule K V} (hU : IsDecomposition U) {σ : Fin (d + 1) → K}
    (hX : ∀ (i : Fin (d + 1)) {v : V}, v ∈ U i → X v = σ i • v) :
    X = endOfDecomposition hU σ := by
  ext v
  refine Submodule.iSup_induction (motive := fun x ↦ X x = endOfDecomposition hU σ x) U
    (hU.iSup_eq_top.symm ▸ Submodule.mem_top) (fun i x hx ↦ ?_) (by simp)
    fun _ _ hx hy ↦ by simp [map_add, hx, hy]
  rw [hX i hx, endOfDecomposition_apply_mem hU σ hx]

private lemma isEigenspaceOrdering_of_le_eigenspace {X : Module.End K V} {d : ℕ}
    {U : Fin (d + 1) → Submodule K V} {σ : Fin (d + 1) → K}
    (hσ : Function.Injective σ) (hne : ∀ i, U i ≠ ⊥) (htop : ⨆ i, U i = ⊤)
    (hle : ∀ i, U i ≤ X.eigenspace (σ i)) :
    IsEigenspaceOrdering X U σ := by
  rw [isEigenspaceOrdering_def]
  refine ⟨hσ, fun i ↦ le_antisymm (hle i) fun w hw ↦ ?_, hne, htop⟩
  let S : Submodule K V := ⨆ (j : Fin (d + 1)) (_ : j ≠ i), U j
  have hsup : U i ⊔ S = ⊤ :=
    eq_top_iff.mpr <| htop ▸ iSup_le fun j ↦ by
      by_cases hji : j = i
      · subst hji; exact le_sup_left
      · exact le_sup_of_le_right (le_iSup₂ (f := fun (k : Fin (d + 1)) (_ : k ≠ i) ↦ U k) j hji)
  rcases Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top : w ∈ _) with ⟨u, hu, z, hz, rfl⟩
  have hz_eig₁ : z ∈ X.eigenspace (σ i) := by
    rw [show z = (u + z) - u by abel]
    exact (X.eigenspace (σ i)).sub_mem hw (hle i hu)
  have hS_le : S ≤ ⨆ (j : Fin (d + 1)) (_ : j ≠ i), X.eigenspace (σ j) :=
    iSup₂_le fun j hj ↦ le_iSup₂_of_le j hj (hle j)
  have hz0 : z = 0 :=
    Submodule.disjoint_def.mp ((X.eigenspaces_iSupIndep.comp hσ) i) z hz_eig₁ (hS_le hz)
  rwa [hz0, add_zero]

/-- When `σ : Fin (d + 1) → K` is injective, `(U, σ)` is an eigenspace ordering of
`endOfDecomposition hU σ`. -/
theorem isEigenspaceOrdering_endOfDecomposition {d : ℕ} {U : Fin (d + 1) → Submodule K V}
    (hU : IsDecomposition U) {σ : Fin (d + 1) → K} (hσ : Function.Injective σ) :
    IsEigenspaceOrdering (endOfDecomposition hU σ) U σ :=
  isEigenspaceOrdering_of_le_eigenspace hσ hU.ne_bot hU.iSup_eq_top fun _ _ hv ↦
    mem_eigenspace_iff.mpr (endOfDecomposition_apply_mem hU σ hv)

/-- For two endomorphisms `X` and `Y` sharing a common eigenspace decomposition `U` with
eigenvalue sequences `σ` and `τ`, `σ` and `τ` are affine equivalent if and only if `X` and `Y`
are affine equivalent. -/
theorem isAffineEquivSeq_iff_isAffineEquiv {X Y : Module.End K V} {d : ℕ}
    {U : Fin (d + 1) → Submodule K V} {σ τ : Fin (d + 1) → K}
    (hX : IsEigenspaceOrdering X U σ) (hY : IsEigenspaceOrdering Y U τ) :
    IsAffineEquivSeq σ τ ↔ IsAffineEquiv X Y := by
  rw [isAffineEquivSeq_def, isAffineEquiv_def]
  constructor
  · rintro ⟨r, s, hr, hseq⟩
    refine ⟨r, s, hr, ?_⟩
    ext v
    refine Submodule.iSup_induction (motive := fun x ↦ X x = (r • Y + s • 1) x) U
      (hX.2.2.2.symm ▸ Submodule.mem_top) (fun i x hx ↦ ?_) (by simp)
      fun _ _ hx hy ↦ by simp [map_add, hx, hy]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hX.apply_mem hx,
      hY.apply_mem hx, smul_smul, ← add_smul, hseq i]
  · rintro ⟨r, s, hr, rfl⟩
    refine ⟨r, s, hr, fun i ↦ ?_⟩
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hX.2.2.1 i)
    have h1 := hX.apply_mem hv
    simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hY.apply_mem hv,
      smul_smul, ← add_smul] at h1
    have hsub : (σ i - (r * τ i + s)) • v = 0 := by rw [sub_smul, ← h1, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv0)

end AffineEquivSequencesAndOperators

section ReducedReduction

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Over a characteristic-zero field, every `1`-recurrent bidiagonal pair ordering `(A, A')` of
diameter `d` admits affine-equivalent endomorphisms `B` and `B'` forming a reduced bidiagonal
pair on the same eigenspace decompositions `W` and `W'`. -/
theorem exists_isReducedBidiagonalPair_of_isOneRecurrentSeq [CharZero K]
    {A A' : Module.End K V} {d : ℕ} {W W' : Fin (d + 1) → Submodule K V}
    {θ θ' : Fin (d + 1) → K} (h : IsBidiagonalPairOrdering A A' W W' θ θ')
    (hθ : IsOneRecurrentSeq θ) (hθ' : IsOneRecurrentSeq θ') :
    ∃ B B' : Module.End K V,
      IsAffineEquiv A B ∧ IsAffineEquiv A' B' ∧
      IsBidiagonalPairOrdering B B' W W' (reducedEigenval d) (revReducedEigenval d) ∧
      IsReducedBidiagonalPair B B' := by
  have haff₁ : IsAffineEquivSeq (reducedEigenval d) θ :=
    isAffineEquivSeq_of_isOneRecurrentSeq (reducedEigenval_injective d) h.1.1
      (isOneRecurrentSeq_reducedEigenval d) hθ
  have haff₂ : IsAffineEquivSeq (revReducedEigenval d) θ' :=
    isAffineEquivSeq_of_isOneRecurrentSeq (revReducedEigenval_injective d) h.2.1.1
      (isOneRecurrentSeq_revReducedEigenval d) hθ'
  rw [isAffineEquivSeq_def] at haff₁ haff₂
  rcases haff₁ with ⟨r, s, hr, hseq₁⟩
  rcases haff₂ with ⟨t, u, ht, hseq₂⟩
  let B : Module.End K V := r • A + s • 1
  let B' : Module.End K V := t • A' + u • 1
  have hBA : IsAffineEquiv B A := (isAffineEquiv_def B A).mpr ⟨r, s, hr, rfl⟩
  have hB'A' : IsAffineEquiv B' A' := (isAffineEquiv_def B' A').mpr ⟨t, u, ht, rfl⟩
  have hord : IsBidiagonalPairOrdering B B' W W' (reducedEigenval d) (revReducedEigenval d) := by
    have hshift := h.affineShift hr ht s u
    have heq₁ : (fun i ↦ r * θ i + s) = reducedEigenval d := funext fun i ↦ (hseq₁ i).symm
    have heq₂ : (fun i ↦ t * θ' i + u) = revReducedEigenval d := funext fun i ↦ (hseq₂ i).symm
    rwa [heq₁, heq₂] at hshift
  exact ⟨B, B', hBA.symm, hB'A'.symm, hord,
    (isReducedBidiagonalPair_def B B').mpr ⟨d, W, W', hord⟩⟩

/-- Over a characteristic-zero field, every bidiagonal triple ordering `(A, A', A'')` of
diameter `d` whose first eigenvalue sequence `θ` is `1`-recurrent admits affine-equivalent
endomorphisms `B`, `B'`, and `B''` forming a reduced bidiagonal triple on the same eigenspace
decompositions `W`, `W'`, and `W''`. -/
theorem exists_isReducedBidiagonalTriple_of_isOneRecurrentSeq [CharZero K]
    {A A' A'' : Module.End K V} {d : ℕ} {W W' W'' : Fin (d + 1) → Submodule K V}
    {θ θ' θ'' : Fin (d + 1) → K}
    (h : IsBidiagonalTripleOrdering A A' A'' W W' W'' θ θ' θ'')
    (hθ : IsOneRecurrentSeq θ) :
    ∃ B B' B'' : Module.End K V,
      IsAffineEquiv A B ∧ IsAffineEquiv A' B' ∧ IsAffineEquiv A'' B'' ∧
      IsBidiagonalTripleOrdering B B' B'' W W' W''
        (reducedEigenval d) (reducedEigenval d) (reducedEigenval d) ∧
      IsReducedBidiagonalTriple B B' B'' := by
  obtain ⟨hθ', hθ''⟩ := h.isOneRecurrentSeq_of_left hθ
  have haff₁ : IsAffineEquivSeq (reducedEigenval d) θ :=
    isAffineEquivSeq_of_isOneRecurrentSeq (reducedEigenval_injective d) h.1.1
      (isOneRecurrentSeq_reducedEigenval d) hθ
  have haff₂ : IsAffineEquivSeq (reducedEigenval d) θ' :=
    isAffineEquivSeq_of_isOneRecurrentSeq (reducedEigenval_injective d) h.2.1.1
      (isOneRecurrentSeq_reducedEigenval d) hθ'
  have haff₃ : IsAffineEquivSeq (reducedEigenval d) θ'' :=
    isAffineEquivSeq_of_isOneRecurrentSeq (reducedEigenval_injective d) h.2.2.1.1
      (isOneRecurrentSeq_reducedEigenval d) hθ''
  rw [isAffineEquivSeq_def] at haff₁ haff₂ haff₃
  rcases haff₁ with ⟨r, s, hr, hseq₁⟩
  rcases haff₂ with ⟨t, u, ht, hseq₂⟩
  rcases haff₃ with ⟨v, w, hv, hseq₃⟩
  let B : Module.End K V := r • A + s • 1
  let B' : Module.End K V := t • A' + u • 1
  let B'' : Module.End K V := v • A'' + w • 1
  have hBA : IsAffineEquiv B A := (isAffineEquiv_def B A).mpr ⟨r, s, hr, rfl⟩
  have hB'A' : IsAffineEquiv B' A' := (isAffineEquiv_def B' A').mpr ⟨t, u, ht, rfl⟩
  have hB''A'' : IsAffineEquiv B'' A'' := (isAffineEquiv_def B'' A'').mpr ⟨v, w, hv, rfl⟩
  have hord : IsBidiagonalTripleOrdering B B' B'' W W' W''
      (reducedEigenval d) (reducedEigenval d) (reducedEigenval d) := by
    have hshift := h.affineShift hr ht hv s u w
    have heq₁ : (fun i ↦ r * θ i + s) = reducedEigenval d := funext fun i ↦ (hseq₁ i).symm
    have heq₂ : (fun i ↦ t * θ' i + u) = reducedEigenval d := funext fun i ↦ (hseq₂ i).symm
    have heq₃ : (fun i ↦ v * θ'' i + w) = reducedEigenval d := funext fun i ↦ (hseq₃ i).symm
    rwa [heq₁, heq₂, heq₃] at hshift
  exact ⟨B, B', B'', hBA.symm, hB'A'.symm, hB''A''.symm, hord,
    (isReducedBidiagonalTriple_def B B' B'').mpr ⟨d, W, W', W'', hord⟩⟩

end ReducedReduction

section Witnesses

private lemma eigenspaceOrdering_fin_three {X : Module.End ℚ (Fin 3 → ℚ)}
    (v₀ v₁ v₂ : Fin 3 → ℚ) (hv₀ : v₀ ≠ 0) (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (μ : Fin 3 → ℚ) (hμ : Function.Injective μ)
    (hXv₀ : X v₀ = μ 0 • v₀) (hXv₁ : X v₁ = μ 1 • v₁) (hXv₂ : X v₂ = μ 2 • v₂)
    (hspan : ∀ v : Fin 3 → ℚ, ∃ c₀ c₁ c₂ : ℚ, v = c₀ • v₀ + c₁ • v₁ + c₂ • v₂) :
    IsEigenspaceOrdering X
      ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}, Submodule.span ℚ {v₂}] μ := by
  let M : Fin 3 → Submodule ℚ (Fin 3 → ℚ) :=
    ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}, Submodule.span ℚ {v₂}]
  have hne : ∀ i : Fin 3, M i ≠ ⊥ := fun i hbot ↦ by
    fin_cases i
    · exact hv₀ (show v₀ ∈ (⊥ : Submodule ℚ (Fin 3 → ℚ)) from hbot ▸ Submodule.subset_span rfl)
    · exact hv₁ (show v₁ ∈ (⊥ : Submodule ℚ (Fin 3 → ℚ)) from hbot ▸ Submodule.subset_span rfl)
    · exact hv₂ (show v₂ ∈ (⊥ : Submodule ℚ (Fin 3 → ℚ)) from hbot ▸ Submodule.subset_span rfl)
  have htop : (⨆ i : Fin 3, M i) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    obtain ⟨c₀, c₁, c₂, rfl⟩ := hspan v
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact le_iSup M 0 (Submodule.mem_span_singleton.mpr ⟨c₀, rfl⟩)
    · exact le_iSup M 1 (Submodule.mem_span_singleton.mpr ⟨c₁, rfl⟩)
    · exact le_iSup M 2 (Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩)
  have hle : ∀ i : Fin 3, M i ≤ X.eigenspace (μ i) := fun i ↦ by
    fin_cases i
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_eigenspace_iff.mpr hXv₀))
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_eigenspace_iff.mpr hXv₁))
    · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (mem_eigenspace_iff.mpr hXv₂))
  exact isEigenspaceOrdering_of_le_eigenspace hμ hne htop hle

private lemma map_succ_fin_three {Y : Module.End ℚ (Fin 3 → ℚ)} {v₀ v₁ v₂ : Fin 3 → ℚ}
    {a₀ b₀ a₁ b₁ c₂ : ℚ}
    (h₀ : Y v₀ = a₀ • v₀ + b₀ • v₁) (h₁ : Y v₁ = a₁ • v₁ + b₁ • v₂) (h₂ : Y v₂ = c₂ • v₂)
    (i : Fin 3) :
    (![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}, Submodule.span ℚ {v₂}] i).map Y ≤
      ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}, Submodule.span ℚ {v₂}] i ⊔
        subAt ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}, Submodule.span ℚ {v₂}]
          ((i : ℤ) + 1) := by
  let M : Fin 3 → Submodule ℚ (Fin 3 → ℚ) :=
    ![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}, Submodule.span ℚ {v₂}]
  change (M i).map Y ≤ M i ⊔ subAt M ((i : ℤ) + 1)
  fin_cases i <;> dsimp
  · rw [show subAt M (1 : ℤ) = M 1 from subAt_natCast M (by decide : 1 ≤ 2)]
    change (Submodule.span ℚ {v₀}).map Y ≤ Submodule.span ℚ {v₀} ⊔ Submodule.span ℚ {v₁}
    rw [Submodule.map_span, Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, h₀]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨a₀, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨b₀, rfl⟩)
  · rw [show subAt M (2 : ℤ) = M 2 from subAt_natCast M (by decide : 2 ≤ 2)]
    change (Submodule.span ℚ {v₁}).map Y ≤ Submodule.span ℚ {v₁} ⊔ Submodule.span ℚ {v₂}
    rw [Submodule.map_span, Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, h₁]
    exact Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨a₁, rfl⟩)
      (Submodule.mem_span_singleton.mpr ⟨b₁, rfl⟩)
  · rw [subAt_gt M (by decide : (2 : ℤ) < 3), sup_bot_eq]
    change (Submodule.span ℚ {v₂}).map Y ≤ Submodule.span ℚ {v₂}
    rw [Submodule.map_span, Set.image_singleton, Submodule.span_le, Set.singleton_subset_iff,
      SetLike.mem_coe, h₂]
    exact Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩

private lemma bijOn_fin_three {C : Module.End ℚ (Fin 3 → ℚ)} {v₀ v₁ v₂ : Fin 3 → ℚ}
    (hv₂ : v₂ ≠ 0) {c : ℚ} (hc : c ≠ 0) (hC2 : (C ^ 2) v₀ = c • v₂) (i : Fin 3)
    (hi : 2 * (i : ℕ) ≤ 2) :
    Set.BijOn (⇑(C ^ (2 - 2 * (i : ℕ))))
      (![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}, Submodule.span ℚ {v₂}] i :
        Set (Fin 3 → ℚ))
      (![Submodule.span ℚ {v₀}, Submodule.span ℚ {v₁}, Submodule.span ℚ {v₂}]
        ⟨2 - (i : ℕ), by omega⟩ : Set (Fin 3 → ℚ)) := by
  have hi_cases : i = 0 ∨ i = 1 := by fin_cases i <;> simp_all
  rcases hi_cases with rfl | rfl
  · change Set.BijOn (⇑(C ^ 2)) (Submodule.span ℚ {v₀} : Set (Fin 3 → ℚ))
      (Submodule.span ℚ {v₂} : Set (Fin 3 → ℚ))
    refine ⟨fun x hx ↦ ?_, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [map_smul, hC2, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨a * c, rfl⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
      obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul, map_smul, hC2, smul_smul, smul_smul] at hxy
      have h0 : (a * c - b * c) • v₂ = 0 := by rw [sub_smul, hxy, sub_self]
      rw [mul_right_cancel₀ hc (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv₂))]
    · obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
      exact ⟨(b * c⁻¹) • v₀, Submodule.mem_span_singleton.mpr ⟨b * c⁻¹, rfl⟩,
        by rw [map_smul, hC2, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]⟩
  · change Set.BijOn (⇑(C ^ 0)) (Submodule.span ℚ {v₁} : Set (Fin 3 → ℚ))
      (Submodule.span ℚ {v₁} : Set (Fin 3 → ℚ))
    rw [pow_zero, one_eq_id]
    exact Set.bijOn_id _

/-- Positive non-vacuity witness on `Fin 3 → ℚ` (diameter `d = 2`, non-trivial recurrence step
`i = 0` with `i + 2 ≤ 2`): an explicit `3 × 3` bidiagonal pair ordering `(A₁, A₁')` with
non-reduced `1`-recurrent eigenvalue sequences `θ = ![0, 1, 2]` and `θ' = ![5, 3, 1]` satisfying
`(θ 2 - θ 1) / (θ 1 - θ 0) = (θ' 1 - θ' 0) / (θ' 2 - θ' 1) = 1` and reducing affinely to a
reduced bidiagonal pair `(B, B')`. -/
theorem exists_bidiagonalPair_recurrence_fin_three :
    ∃ (A₁ A₁' : Module.End ℚ (Fin 3 → ℚ))
      (W W' : Fin 3 → Submodule ℚ (Fin 3 → ℚ)),
      IsBidiagonalPairOrdering A₁ A₁' W W' ![0, 1, 2] ![5, 3, 1] ∧
        ((![0, 1, 2] : Fin 3 → ℚ) 2 - (![0, 1, 2] : Fin 3 → ℚ) 1) /
          ((![0, 1, 2] : Fin 3 → ℚ) 1 - (![0, 1, 2] : Fin 3 → ℚ) 0) =
        ((![5, 3, 1] : Fin 3 → ℚ) 1 - (![5, 3, 1] : Fin 3 → ℚ) 0) /
          ((![5, 3, 1] : Fin 3 → ℚ) 2 - (![5, 3, 1] : Fin 3 → ℚ) 1) ∧
        ∃ B B' : Module.End ℚ (Fin 3 → ℚ),
          IsAffineEquiv A₁ B ∧ IsAffineEquiv A₁' B' ∧ IsReducedBidiagonalPair B B' := by
  let A : Module.End ℚ (Fin 3 → ℚ) :=
    { toFun := fun v ↦ ![-2 * v 0, 0, 2 * v 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let A' : Module.End ℚ (Fin 3 → ℚ) :=
    { toFun := fun v ↦ ![2 * v 0, 2 * v 0, 4 * v 1 - 2 * v 2]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp <;> ring }
  let e₀ : Fin 3 → ℚ := ![1, 0, 0]
  let e₁ : Fin 3 → ℚ := ![0, 1, 0]
  let e₂ : Fin 3 → ℚ := ![0, 0, 1]
  let u₀ : Fin 3 → ℚ := ![1, 1, 1]
  let u₁ : Fin 3 → ℚ := ![0, 1, 2]
  have he₀ : e₀ ≠ 0 := fun h ↦ by simpa [e₀] using congr_fun h 0
  have he₁ : e₁ ≠ 0 := fun h ↦ by simpa [e₁] using congr_fun h 1
  have he₂ : e₂ ≠ 0 := fun h ↦ by simpa [e₂] using congr_fun h 2
  have hu₀ : u₀ ≠ 0 := fun h ↦ by simpa [u₀] using congr_fun h 0
  have hu₁ : u₁ ≠ 0 := fun h ↦ by simpa [u₁] using congr_fun h 1
  let W : Fin 3 → Submodule ℚ (Fin 3 → ℚ) :=
    ![Submodule.span ℚ {e₀}, Submodule.span ℚ {e₁}, Submodule.span ℚ {e₂}]
  let W' : Fin 3 → Submodule ℚ (Fin 3 → ℚ) :=
    ![Submodule.span ℚ {u₀}, Submodule.span ℚ {u₁}, Submodule.span ℚ {e₂}]
  have hW : IsEigenspaceOrdering A W (reducedEigenval 2) :=
    eigenspaceOrdering_fin_three e₀ e₁ e₂ he₀ he₁ he₂ (reducedEigenval 2)
      (reducedEigenval_injective 2)
      (by ext i; fin_cases i <;> simp [A, e₀, reducedEigenval_def])
      (by ext i; fin_cases i <;> simp [A, e₁, reducedEigenval_def])
      (by ext i; fin_cases i <;> simp [A, e₂, reducedEigenval_def]; norm_num)
      fun v ↦ ⟨v 0, v 1, v 2, by ext i; fin_cases i <;> simp [e₀, e₁, e₂]⟩
  have hW' : IsEigenspaceOrdering A' W' (revReducedEigenval 2) :=
    eigenspaceOrdering_fin_three u₀ u₁ e₂ hu₀ hu₁ he₂ (revReducedEigenval 2)
      (revReducedEigenval_injective 2)
      (by ext i; fin_cases i <;> simp [A', u₀, revReducedEigenval_def]; norm_num)
      (by ext i; fin_cases i <;> simp [A', u₁, revReducedEigenval_def]; norm_num)
      (by ext i; fin_cases i <;> simp [A', e₂, revReducedEigenval_def]; norm_num)
      fun v ↦ ⟨v 0, v 1 - v 0, v 2 - 2 * v 1 + v 0,
        by ext i; fin_cases i <;> simp [u₀, u₁, e₂]; ring⟩
  have hmapA' : ∀ i : Fin 3, (W i).map A' ≤ W i ⊔ subAt W ((i : ℤ) + 1) :=
    map_succ_fin_three (a₀ := 2) (b₀ := 2) (a₁ := 0) (b₁ := 4) (c₂ := -2)
      (by ext i; fin_cases i <;> simp [A', e₀, e₁])
      (by ext i; fin_cases i <;> simp [A', e₁, e₂])
      (by ext i; fin_cases i <;> simp [A', e₂])
  have hmapA : ∀ i : Fin 3, (W' i).map A ≤ W' i ⊔ subAt W' ((i : ℤ) + 1) :=
    map_succ_fin_three (a₀ := -2) (b₀ := 2) (a₁ := 0) (b₁ := 4) (c₂ := 2)
      (by ext i; fin_cases i <;> simp [A, u₀, u₁]; norm_num)
      (by ext i; fin_cases i <;> simp [A, u₁, e₂]; norm_num)
      (by ext i; fin_cases i <;> simp [A, e₂])
  have hC1 : ((A' * A - A * A') ^ 2) e₀ = (32 : ℚ) • e₂ := by
    rw [sq, mul_apply_eq_comp]
    ext i; fin_cases i <;> simp [A, A', e₀, e₂]; norm_num
  have hC2 : ((A * A' - A' * A) ^ 2) u₀ = (32 : ℚ) • e₂ := by
    rw [sq, mul_apply_eq_comp]
    ext i; fin_cases i <;> simp [A, A', u₀, e₂]; norm_num
  have hord : IsBidiagonalPairOrdering A A' W W' (reducedEigenval 2) (revReducedEigenval 2) :=
    ⟨hW, hW', hmapA', hmapA, bijOn_fin_three he₂ (by norm_num) hC1,
      bijOn_fin_three he₂ (by norm_num) hC2⟩
  let A₁ : Module.End ℚ (Fin 3 → ℚ) := (1 / 2 : ℚ) • A + (1 : ℚ) • 1
  let A₁' : Module.End ℚ (Fin 3 → ℚ) := (1 : ℚ) • A' + (3 : ℚ) • 1
  have hord₁ : IsBidiagonalPairOrdering A₁ A₁' W W' ![0, 1, 2] ![5, 3, 1] := by
    have hs := hord.affineShift (r := (1 / 2 : ℚ)) (t := (1 : ℚ)) (by norm_num) (by norm_num) 1 3
    have hθ₁ : (fun i : Fin 3 ↦ (1 / 2 : ℚ) * reducedEigenval 2 i + 1) = ![0, 1, 2] := by
      ext i; fin_cases i <;> simp [reducedEigenval_def]; norm_num
    have hθ₁' : (fun i : Fin 3 ↦ (1 : ℚ) * revReducedEigenval 2 i + 3) = ![5, 3, 1] := by
      ext i; fin_cases i <;> simp [revReducedEigenval_def] <;> norm_num
    rwa [hθ₁, hθ₁'] at hs
  have hrat := hord₁.recurrence_ratio_eq (i := 0) (by decide : 0 + 2 ≤ 2)
  have hrec_θ : IsOneRecurrentSeq (![0, 1, 2] : Fin 3 → ℚ) := by
    rw [isOneRecurrentSeq_def]
    intro i hi
    have hi0 : i = 0 := by omega
    subst hi0
    norm_num
  obtain ⟨B, B', hAB, hA'B', _, hred⟩ :=
    exists_isReducedBidiagonalPair_of_isOneRecurrentSeq hord₁ hrec_θ
      (hord₁.isOneRecurrentSeq_iff.mp hrec_θ)
  exact ⟨A₁, A₁', W, W', hord₁, hrat, B, B', hAB, hA'B', hred⟩

/-- Sharpness witness on `Fin 3 → ℚ` (diameter `d = 2`): the injective scalar sequence
`![0, 1, 3]` is not `1`-recurrent and is not affine equivalent to `reducedEigenval 2`. -/
theorem not_isAffineEquivSeq_nonOneRecurrent_fin_three :
    Function.Injective (![0, 1, 3] : Fin 3 → ℚ) ∧
      ¬ IsOneRecurrentSeq (![0, 1, 3] : Fin 3 → ℚ) ∧
      ¬ IsAffineEquivSeq (![0, 1, 3] : Fin 3 → ℚ) (reducedEigenval 2) := by
  refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all, fun hrec ↦ ?_,
    fun haff ↦ ?_⟩
  · have h0 := (isOneRecurrentSeq_def (![0, 1, 3] : Fin 3 → ℚ)).mp hrec 0 (by decide)
    norm_num at h0
  · rw [isAffineEquivSeq_def] at haff
    rcases haff with ⟨r, s, _, hseq⟩
    have h0 := hseq 0
    have h1 := hseq 1
    have h2 := hseq 2
    simp only [reducedEigenval_def] at h0 h1 h2
    norm_num at h0 h1 h2
    linarith

end Witnesses

end PaperLib.Module.End

