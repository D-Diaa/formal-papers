module

public import PaperLib.NumberTheory.Automorphic.KlingenParabolicConstantTerm.KlingenParabolicBruhat
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Klingen Parabolic Induction, Cuspidal Bruhat-Cell Vanishing, and Constant-Term Unfolding

Combinatorial unipotent corank `d' = r' - k - t` for admissible double cosets in
`Q_{r'} \ U(n, n) / Q_r`, exact conjugation embedding
`w_{r',r}(k, t) · leviEmbed(1, U_{d'}^{(n-r)}) · w_{r',r}(k, t)⁻¹ ≤ U_{r'}`, Klingen parabolic
induction from cuspidal functions on `U(n - r, n - r)`, constant-term and intertwining operators,
vanishing of cuspidal Bruhat cells with `d' ≥ 1` (and hence all constant terms `E_{Q_r, Q_{r'}}`
for `r' > r`), exact rank-1 three-cell constant-term reduction
`E_{Q_1, Q_1}(g, s; f_s) = f_s(g) + (M_{w_1}(s) f_s)(g)` (and its 2-cell `n = 1` specialization),
and exact Levi equivariance of `M_{w_1}(s)`, proved strictly from standard Lean axioms.

## Main definitions

* `inducedParabolicRank`, `admissibleCells`: induced unipotent corank `d' = r' - k - t` and the
  finite set of admissible double-coset parameters `(k, t)` in `Q_{r'} \ U(n, n) / Q_r`.
* `bruhatUnipotentEmbed`, `klingenWeylMidUnipotentEmbed`: Bruhat-cell unipotent conjugation
  embeddings `U_{d'}^{(n-r)} →* U_{r'}` and `U_1^{(n-1)} →* U_1^{(n)}`.
* `unipotentConj`: conjugation action of `Q_r` on `U_r`.
* `klingenWeight`, `IsCuspidalUnitary`, `IsKlingenInducedSection`: normalized Klingen induction
  weight, cuspidality on `U(m, m)`, and Klingen parabolically induced sections.
* `klingenConstantTerm`, `klingenIntertwiningOp`: constant-term and intertwining operators along
  `Q_{r'}` and `w ∈ U(n, n)`.
* `klingenEisensteinBruhat`, `klingenEisensteinRankOne`, `klingenEisensteinRankOneN1`:
  Bruhat-grouped and rank-1 Klingen Eisenstein series.

## Main results

* `inducedParabolicRank_le`, `inducedParabolicRank_pos_of_lt`, `inducedParabolicRank_eq_zero_iff`:
  combinatorial bounds on `d' = r' - k - t` for admissible double cosets.
* `bruhatRep_conj_leviEmbed_unipotent_mem`, `bruhatUnipotentEmbed_injective`: exact conjugation
  inclusion into `U_{r'}` and injectivity of `bruhatUnipotentEmbed`.
* `klingenWeylMid_inv`, `klingenWeylMid_mul_unipotentEmbed`: involution property and intertwining
  relation for the rank-1 middle Weyl element `w_mid`.
* `bruhatCell_integral_eq_zero_of_cuspidal`, `klingenConstantTerm_eq_zero_of_lt`: cuspidal
  vanishing of Bruhat cells with `d' ≥ 1` and of all constant terms `E_{Q_r, Q_{r'}}` for
  `r < r'`.
* `klingenConstantTerm_rankOne_eq_add_intertwining`, `klingenConstantTerm_rankOne_n1`: exact
  rank-1 constant-term reduction for `n ≥ 2` and `n = 1`.
* `klingenIntertwiningOp_w1_leviEmbed`, `klingenIntertwiningOp_w1_leviEmbed_gl`: exact Levi
  equivariance of the rank-1 intertwining operator `M_{w_1}(s)`.

## References

* H. Klingen, *Zum Darstellungssatz für Siegelsche Modulformen*, Math. Z. 102 (1967), 30–43,
  DOI:10.1007/bf01110283.
* S. Böcherer, *Über die Fourier-Jacobi-Entwicklung Siegelscher Eisensteinreihen*, Math. Z. 183
  (1983), 21–46, DOI:10.1007/bf01187213.
* H. Klingen, *Introductory Lectures on Siegel Modular Forms*, Cambridge University Press,
  1990, DOI:10.1017/cbo9780511619878.
* C. Moeglin and J. L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, DOI:10.1017/cbo9780511470905.
* G. Shimura, *Eisenstein series and zeta functions on symplectic groups*, Invent. Math. 119
  (1995), 539–584, DOI:10.1007/bf01245192.
* D. Bump, *Automorphic Forms and Representations*, Cambridge University Press, 1997,
  DOI:10.1017/cbo9780511609572.
* E. Urban, *Selmer groups and the Eisenstein-Klingen ideal*, Duke Math. J. 106 (2001), 485–525,
  DOI:10.1215/s0012-7094-01-10633-9.
-/

public section
open Matrix MeasureTheory
namespace PaperLib.NumberTheory.Automorphic.UnitaryKlingen

/-! ### 1. Induced Parabolic Rank and Exact Bruhat-Cell Unipotent Radical Embedding -/
section InducedUnipotent

/-- The induced unipotent corank `d' = r' - k - t` on `U(n - r, n - r)` attached to a double
coset with invariants `(k, t)` in `Q_{r'} \ U(n, n) / Q_r`. -/
@[expose] def inducedParabolicRank (r' k t : ℕ) : ℕ := r' - k - t

@[grind =] theorem inducedParabolicRank_apply (r' k t : ℕ) :
    inducedParabolicRank r' k t = r' - k - t := rfl

/-- For every admissible double coset `(k, t)` in `Q_{r'} \ U(n, n) / Q_r`, the induced unipotent
corank satisfies `r' - k - t ≤ n - r`. -/
theorem inducedParabolicRank_le {n r' r k t : ℕ}
    (hadm : IsAdmissibleDoubleCoset n r' r k t) : inducedParabolicRank r' k t ≤ n - r := by
  rw [isAdmissibleDoubleCoset_iff] at hadm
  rcases hadm with ⟨h1, h2, h3⟩; simp only [le_min_iff] at h1 h2; rw [inducedParabolicRank_apply]
  omega

/-- Whenever `r < r'`, every admissible double coset `(k, t)` in `Q_{r'} \ U(n, n) / Q_r` has
strictly positive induced unipotent corank `0 < r' - k - t`. -/
theorem inducedParabolicRank_pos_of_lt {n r' r k t : ℕ}
    (hadm : IsAdmissibleDoubleCoset n r' r k t) (hlt : r < r') :
    0 < inducedParabolicRank r' k t := by
  rw [isAdmissibleDoubleCoset_iff] at hadm
  rcases hadm with ⟨h1, h2, _⟩; simp only [le_min_iff] at h1 h2; rw [inducedParabolicRank_apply]
  omega

/-- For an admissible double coset `(k, t)`, the induced corank vanishes iff `k + t = r'`. -/
theorem inducedParabolicRank_eq_zero_iff {n r' r k t : ℕ}
    (hadm : IsAdmissibleDoubleCoset n r' r k t) : inducedParabolicRank r' k t = 0 ↔ k + t = r' := by
  rw [isAdmissibleDoubleCoset_iff] at hadm
  rcases hadm with ⟨h1, h2, _⟩; simp only [le_min_iff] at h1 h2; rw [inducedParabolicRank_apply]
  omega

theorem inducedParabolicRank_one_one_zero : inducedParabolicRank 1 1 0 = 0 := by rfl
theorem inducedParabolicRank_one_zero_one : inducedParabolicRank 1 0 1 = 0 := by rfl
theorem inducedParabolicRank_one_zero_zero : inducedParabolicRank 1 0 0 = 1 := by rfl

/-- The finite set of all admissible double-coset parameter pairs `(k, t)` for
`Q_{r'} \ U(n, n) / Q_r`. -/
def admissibleCells (n r' r : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (r' + 1) ×ˢ Finset.range (r' + 1)).filter
    fun p ↦ p.1 ≤ min r' r ∧ p.2 ≤ min (r' - p.1) (r - p.1) ∧ r' + r ≤ n + p.1 + p.2

theorem admissibleCells_def (n r' r : ℕ) :
    admissibleCells n r' r =
      (Finset.range (r' + 1) ×ˢ Finset.range (r' + 1)).filter
        fun p ↦ p.1 ≤ min r' r ∧ p.2 ≤ min (r' - p.1) (r - p.1) ∧ r' + r ≤ n + p.1 + p.2 := by
  rfl

@[simp, grind =] theorem mem_admissibleCells_iff {n r' r k t : ℕ} :
    (k, t) ∈ admissibleCells n r' r ↔ IsAdmissibleDoubleCoset n r' r k t := by
  rw [admissibleCells_def, isAdmissibleDoubleCoset_iff, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range, Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun ⟨h1, h2, h3⟩ ↦ ?_⟩
  have h1' := le_min_iff.mp h1; have h2' := le_min_iff.mp h2
  exact ⟨⟨by omega, by omega⟩, h1, h2, h3⟩

/-- For `2 ≤ n`, the admissible double-coset invariants of `Q_1 \ U(n, n) / Q_1` are precisely
`(1, 0)`, `(0, 1)`, and `(0, 0)`. -/
theorem admissibleCells_one_one_two_le {n : ℕ} (hn : 2 ≤ n) :
    admissibleCells n 1 1 = {(1, 0), (0, 1), (0, 0)} := by
  ext ⟨k, t⟩; rw [mem_admissibleCells_iff, isAdmissibleDoubleCoset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, le_min_iff]; omega

/-- For `n = 1`, the admissible double-coset invariants of `Q_1 \ U(1, 1) / Q_1` are precisely
`(1, 0)` and `(0, 1)`. -/
theorem admissibleCells_one_one_one : admissibleCells 1 1 1 = {(1, 0), (0, 1)} := by
  ext ⟨k, t⟩; rw [mem_admissibleCells_iff, isAdmissibleDoubleCoset_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, le_min_iff]; omega

section BruhatUnipotentConj
variable {K : Type*} [CommRing K]

private def permSign {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (j : Fin (2 * n)) : K :=
  if j.1 < n then 1 else if (π j).1 < n then -1 else 1

private theorem permSign_mul_self {n : ℕ} (π : Equiv.Perm (Fin (2 * n))) (j : Fin (2 * n)) :
    permSign (K := K) π j * permSign (K := K) π j = 1 := by
  dsimp only [permSign]; split_ifs <;> simp

private theorem signedPermUnitary_conj_apply (σ : K →+* K) {n : ℕ}
    (π : Equiv.Perm (Fin (2 * n))) (hπ : ∀ i, π i.rev = (π i).rev)
    (M : Matrix (Fin (2 * n)) (Fin (2 * n)) K) (i j : Fin (2 * n)) :
    ((signedPermUnitary σ π hπ).1.val * M * ((signedPermUnitary σ π hπ)⁻¹).1.val) i j =
      permSign (K := K) π (π.symm i) * M (π.symm i) (π.symm j) *
        permSign (K := K) π (π.symm j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm j)]
  · rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm i)]
    · rw [signedPermUnitary_val_apply, signedPermUnitary_inv_val_apply]; simp [permSign]
    · intro p _ hp; rw [signedPermUnitary_val_apply]
      have hne : i ≠ π p := fun h ↦ hp (by simpa using congrArg π.symm h.symm); simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro q _ hq; rw [signedPermUnitary_inv_val_apply]
    have hne : j ≠ π q := fun h ↦ hq (by simpa using congrArg π.symm h.symm); simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private def blockIdx (n r : ℕ) (i : Fin (2 * n)) : ℕ :=
  if i.1 < r then 0 else if i.1 < 2 * n - r then 1 else 2

private theorem bruhatPerm_blockIdx_map {n r' r k t : ℕ}
    (hr' : r' ≤ n) (hr : r ≤ n) (hadm : IsAdmissibleDoubleCoset n r' r k t) (p : Fin (2 * n)) :
    let d' := inducedParabolicRank r' k t
    (r ≤ p.1 ∧ p.1 < r + d' → (bruhatPerm hr' hr hadm p).1 < r') ∧
    (r + d' ≤ p.1 ∧ p.1 < 2 * n - r - d' →
      r' ≤ (bruhatPerm hr' hr hadm p).1 ∧ (bruhatPerm hr' hr hadm p).1 < 2 * n - r') ∧
    (2 * n - r - d' ≤ p.1 ∧ p.1 < 2 * n - r →
      2 * n - r' ≤ (bruhatPerm hr' hr hadm p).1) := by
  have hadm' := isAdmissibleDoubleCoset_iff.mp hadm
  have hle1 := le_min_iff.mp hadm'.1; have hle2 := le_min_iff.mp hadm'.2.1
  have _hle3 := hadm'.2.2; dsimp only [inducedParabolicRank]
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_, fun hp ↦ ?_⟩
  · have hlt := bruhatPerm_apply_lt_n hr' hr hadm p (by omega); split_ifs at hlt <;> omega
  · by_cases hpn : p.1 < n
    · have hlt := bruhatPerm_apply_lt_n hr' hr hadm p hpn; split_ifs at hlt <;> omega
    · have hrev : p.rev.1 < n := by rw [Fin.val_rev]; omega
      have hlt := bruhatPerm_apply_lt_n hr' hr hadm p.rev hrev
      have hv := congrArg Fin.val (bruhatPerm_rev hr' hr hadm p)
      rw [Fin.val_rev] at hv hlt; split_ifs at hlt <;> omega
  · have hrev : p.rev.1 < n := by rw [Fin.val_rev]; omega
    have hlt := bruhatPerm_apply_lt_n hr' hr hadm p.rev hrev
    have hv := congrArg Fin.val (bruhatPerm_rev hr' hr hadm p)
    rw [Fin.val_rev] at hv hlt; split_ifs at hlt <;> omega

private theorem blockIdx_block3Equiv {n r' : ℕ} (hr' : r' ≤ n) :
    (∀ i : Fin r', blockIdx n r' (block3Equiv hr' (.inl i)) = 0) ∧
    (∀ i : Fin (2 * (n - r')), blockIdx n r' (block3Equiv hr' (.inr (.inl i))) = 1) ∧
    (∀ i : Fin r', blockIdx n r' (block3Equiv hr' (.inr (.inr i))) = 2) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · have := i.2; unfold blockIdx; rw [block3Equiv_inl_val]; split_ifs; omega
  · have := i.2; unfold blockIdx; rw [block3Equiv_mid_val]; split_ifs <;> omega
  · have := i.2; unfold blockIdx; rw [block3Equiv_inr_val]; split_ifs <;> omega

private theorem heisenbergMat_eq_one_of_blockIdx_le {σ : K →+* K} {m d : ℕ} (hd : d ≤ m)
    (b : Matrix (Fin d) (Fin (2 * (m - d))) K) (z : Matrix (Fin d) (Fin d) K)
    (i j : Fin (2 * m)) (hle : blockIdx m d j ≤ blockIdx m d i) :
    heisenbergMat σ hd b z i j = (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K) i j := by
  rw [heisenbergMat_def, ← (block3Equiv hd).apply_symm_apply i,
    ← (block3Equiv hd).apply_symm_apply j]
  have h1 : ∀ x y : Fin d ⊕ (Fin (2 * (m - d)) ⊕ Fin d),
      (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) K) (block3Equiv hd x) (block3Equiv hd y) =
        if x = y then 1 else 0 := fun x y ↦ by simp [Matrix.one_apply]
  rw [h1]
  rw [← (block3Equiv hd).apply_symm_apply i, ← (block3Equiv hd).apply_symm_apply j] at hle
  have hbi := blockIdx_block3Equiv hd
  rcases hi : (block3Equiv hd).symm i with i0 | (i1 | i2) <;>
    rcases hj : (block3Equiv hd).symm j with j0 | (j1 | j2)
  · simp [Matrix.one_apply]
  · exfalso; rw [hi, hj, hbi.1, hbi.2.1] at hle; omega
  · exfalso; rw [hi, hj, hbi.1, hbi.2.2] at hle; omega
  · simp
  · simp [Matrix.one_apply]
  · exfalso; rw [hi, hj, hbi.2.1, hbi.2.2] at hle; omega
  · simp
  · simp
  · simp [Matrix.one_apply]

private theorem leviEmbed_one_unipotent_eq_one_outside {σ : K →+* K}
    (hσ : Function.Involutive σ) {n r d : ℕ} (hr : r ≤ n) (hd : d ≤ n - r)
    (u₀ : unipotentRadical σ hd) (p q : Fin (2 * n))
    (hnot : ¬ ((r ≤ p.1 ∧ p.1 < r + d ∧ r + d ≤ q.1 ∧ q.1 < 2 * n - r) ∨
      (r + d ≤ p.1 ∧ p.1 < 2 * n - r - d ∧ 2 * n - r - d ≤ q.1 ∧ q.1 < 2 * n - r))) :
    (leviEmbed σ hσ hr (1, u₀.1.1)).1.1.val p q =
      (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K) p q := by
  rw [leviEmbed_val, antiDiagStarInv_one, Units.val_one,
    ← (block3Equiv hr).apply_symm_apply p, ← (block3Equiv hr).apply_symm_apply q]
  have h1 : ∀ x y : Fin r ⊕ (Fin (2 * (n - r)) ⊕ Fin r),
      (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K) (block3Equiv hr x) (block3Equiv hr y) =
        if x = y then 1 else 0 := fun x y ↦ by simp [Matrix.one_apply]
  rw [h1]
  rw [← (block3Equiv hr).apply_symm_apply p, ← (block3Equiv hr).apply_symm_apply q] at hnot
  rcases hp : (block3Equiv hr).symm p with p0 | (p1 | p2) <;>
    rcases hq : (block3Equiv hr).symm q with q0 | (q1 | q2)
  · simp [Matrix.one_apply]
  · simp
  · simp
  · simp
  · rw [block3Mat_apply_mid_mid]
    rcases (exists_unique_heisenbergElem σ hσ hd u₀).exists with ⟨⟨b, z⟩, hz, rfl⟩
    rw [heisenbergElem_val]
    have hle : blockIdx (n - r) d q1 ≤ blockIdx (n - r) d p1 := by
      have hp1 := p1.2; have hq1 := q1.2
      rw [hp, hq, block3Equiv_mid_val, block3Equiv_mid_val] at hnot
      unfold blockIdx; split_ifs <;> omega
    rw [heisenbergMat_eq_one_of_blockIdx_le hd b z p1 q1 hle]; simp [Matrix.one_apply]
  · simp
  · simp
  · simp
  · simp [Matrix.one_apply]

/-- Key algebraic Bruhat-cell conjugation theorem: for every admissible double coset `(k, t)` in
`Q_{r'} \ U(n, n) / Q_r` with induced corank `d' = r' - k - t` and every
`u₀ ∈ U_{d'}^{(n-r)} ≤ U(n - r, n - r)`, conjugating `leviEmbed(1, u₀)` by `bruhatRep(k, t)` lands
in the unipotent radical `U_{r'} ≤ Q_{r'}`. -/
theorem bruhatRep_conj_leviEmbed_unipotent_mem (σ : K →+* K) (hσ : Function.Involutive σ)
    {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (hadm : IsAdmissibleDoubleCoset n r' r k t)
    (u₀ : unipotentRadical σ (inducedParabolicRank_le hadm)) :
    ∃ hq : bruhatRep σ hr' hr hadm * (leviEmbed σ hσ hr (1, u₀.1.1)).1 *
        (bruhatRep σ hr' hr hadm)⁻¹ ∈ klingenParabolic σ n r' hr',
      ⟨bruhatRep σ hr' hr hadm * (leviEmbed σ hσ hr (1, u₀.1.1)).1 *
        (bruhatRep σ hr' hr hadm)⁻¹, hq⟩ ∈ unipotentRadical σ hr' := by
  set w := bruhatRep σ hr' hr hadm; set g₀ := (leviEmbed σ hσ hr (1, u₀.1.1)).1
  set C : Matrix (Fin (2 * n)) (Fin (2 * n)) K := (w * g₀ * w⁻¹).1.val
  have hC_entry : ∀ i j : Fin (2 * n), blockIdx n r' j ≤ blockIdx n r' i →
      C i j = (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) K) i j := by
    intro i j hle
    have hval : C = (bruhatRep σ hr' hr hadm).1.val * g₀.1.val *
        ((bruhatRep σ hr' hr hadm)⁻¹).1.val := rfl
    rw [hval, bruhatRep_def, signedPermUnitary_conj_apply]
    set π := bruhatPerm hr' hr hadm; set p := π.symm i; set q := π.symm j
    have hp_i : π p = i := π.apply_symm_apply i; have hq_j : π q = j := π.apply_symm_apply j
    have hmap_p := bruhatPerm_blockIdx_map hr' hr hadm p
    have hmap_q := bruhatPerm_blockIdx_map hr' hr hadm q
    have hnot : ¬ ((r ≤ p.1 ∧ p.1 < r + inducedParabolicRank r' k t ∧
        r + inducedParabolicRank r' k t ≤ q.1 ∧ q.1 < 2 * n - r) ∨
        (r + inducedParabolicRank r' k t ≤ p.1 ∧ p.1 < 2 * n - r - inducedParabolicRank r' k t ∧
        2 * n - r - inducedParabolicRank r' k t ≤ q.1 ∧ q.1 < 2 * n - r)) := by
      rintro (⟨hp1, hp2, hq1, hq2⟩ | ⟨hp1, hp2, hq1, hq2⟩)
      · have hi0 : i.1 < r' := hp_i ▸ hmap_p.1 ⟨hp1, hp2⟩
        have hj_ge : r' ≤ j.1 := by
          by_cases hq_mid : q.1 < 2 * n - r - inducedParabolicRank r' k t
          · exact (hq_j ▸ hmap_q.2.1 ⟨hq1, hq_mid⟩).1
          · have h2 := hq_j ▸ hmap_q.2.2 ⟨by omega, hq2⟩; omega
        dsimp only [blockIdx] at hle; split_ifs at hle <;> omega
      · have hi1 : r' ≤ i.1 ∧ i.1 < 2 * n - r' := hp_i ▸ hmap_p.2.1 ⟨hp1, hp2⟩
        have hj2 : 2 * n - r' ≤ j.1 := hq_j ▸ hmap_q.2.2 ⟨hq1, hq2⟩
        dsimp only [blockIdx] at hle; split_ifs at hle <;> omega
    rw [leviEmbed_one_unipotent_eq_one_outside hσ hr (inducedParabolicRank_le hadm) u₀ p q hnot]
    simp only [Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [p, q, permSign_mul_self]
    · have hpq : p ≠ q := fun h ↦ hij (by rw [← hp_i, ← hq_j, h]); simp [hij, hpq]
  let b' : Matrix (Fin r') (Fin (2 * (n - r'))) K :=
    Matrix.of fun i j ↦ C (block3Equiv hr' (.inl i)) (block3Equiv hr' (.inr (.inl j)))
  let c' : Matrix (Fin r') (Fin r') K :=
    Matrix.of fun i j ↦ C (block3Equiv hr' (.inl i)) (block3Equiv hr' (.inr (.inr j)))
  let d' : Matrix (Fin (2 * (n - r'))) (Fin r') K :=
    Matrix.of fun i j ↦ C (block3Equiv hr' (.inr (.inl i))) (block3Equiv hr' (.inr (.inr j)))
  have hbi := blockIdx_block3Equiv hr'
  have hC_blk : C = block3Mat hr' 1 b' c' 0 1 d' 0 0 1 := by
    ext i j; rw [← (block3Equiv hr').apply_symm_apply i, ← (block3Equiv hr').apply_symm_apply j]
    rcases (block3Equiv hr').symm i with i0 | (i1 | i2) <;>
      rcases (block3Equiv hr').symm j with j0 | (j1 | j2)
    · rw [block3Mat_apply_inl_inl, hC_entry _ _ (by rw [hbi.1, hbi.1])]
      simp [Matrix.one_apply]
    · simp [b']
    · simp [c']
    · rw [block3Mat_apply_mid_inl, hC_entry _ _ (by rw [hbi.1, hbi.2.1]; omega)]
      simp
    · rw [block3Mat_apply_mid_mid, hC_entry _ _ (by rw [hbi.2.1, hbi.2.1])]
      simp [Matrix.one_apply]
    · simp [d']
    · rw [block3Mat_apply_inr_inl, hC_entry _ _ (by rw [hbi.1, hbi.2.2]; omega)]
      simp
    · rw [block3Mat_apply_inr_mid, hC_entry _ _ (by rw [hbi.2.1, hbi.2.2]; omega)]
      simp
    · rw [block3Mat_apply_inr_inr, hC_entry _ _ (by rw [hbi.2.2, hbi.2.2])]
      simp [Matrix.one_apply]
  have hQ : w * g₀ * w⁻¹ ∈ klingenParabolic σ n r' hr' :=
    (mem_klingenParabolic_iff_block3 hr').mpr
      ⟨1, 1, b', c', d', by rw [antiDiagStarInv_one]; exact hC_blk⟩
  refine ⟨hQ, ?_⟩; rw [unipotentRadical_def, mem_unipotentRadical_iff_block3]
  exact ⟨b', c', d', hC_blk⟩

/-- The canonical group homomorphism `U_{r'-k-t}^{(n-r)} →* U_{r'}` induced by conjugation by
`bruhatRep σ hr' hr hadm`. -/
noncomputable def bruhatUnipotentEmbed (σ : K →+* K) (hσ : Function.Involutive σ)
    {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n) (hadm : IsAdmissibleDoubleCoset n r' r k t) :
    unipotentRadical σ (inducedParabolicRank_le hadm) →* unipotentRadical σ hr' where
  toFun u₀ :=
    ⟨⟨bruhatRep σ hr' hr hadm * (leviEmbed σ hσ hr (1, u₀.1.1)).1 *
        (bruhatRep σ hr' hr hadm)⁻¹,
      (bruhatRep_conj_leviEmbed_unipotent_mem σ hσ hr' hr hadm u₀).1⟩,
      (bruhatRep_conj_leviEmbed_unipotent_mem σ hσ hr' hr hadm u₀).2⟩
  map_one' := by
    apply Subtype.ext; apply Subtype.ext
    change bruhatRep σ hr' hr hadm * (leviEmbed σ hσ hr 1).1 *
      (bruhatRep σ hr' hr hadm)⁻¹ = 1
    rw [map_one]; simp
  map_mul' u₁ u₂ := by
    apply Subtype.ext; apply Subtype.ext
    change bruhatRep σ hr' hr hadm * (leviEmbed σ hσ hr (1, u₁.1.1 * u₂.1.1)).1 *
      (bruhatRep σ hr' hr hadm)⁻¹ =
      (bruhatRep σ hr' hr hadm * (leviEmbed σ hσ hr (1, u₁.1.1)).1 *
        (bruhatRep σ hr' hr hadm)⁻¹) *
      (bruhatRep σ hr' hr hadm * (leviEmbed σ hσ hr (1, u₂.1.1)).1 *
        (bruhatRep σ hr' hr hadm)⁻¹)
    rw [show (1, u₁.1.1 * u₂.1.1) =
        ((1 : GL (Fin r) K), u₁.1.1) * ((1 : GL (Fin r) K), u₂.1.1) by simp,
      map_mul, Subgroup.coe_mul]; group

theorem bruhatUnipotentEmbed_val (σ : K →+* K) (hσ : Function.Involutive σ)
    {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n) (hadm : IsAdmissibleDoubleCoset n r' r k t)
    (u₀ : unipotentRadical σ (inducedParabolicRank_le hadm)) :
    (bruhatUnipotentEmbed σ hσ hr' hr hadm u₀).1.1 =
      bruhatRep σ hr' hr hadm * (leviEmbed σ hσ hr (1, u₀.1.1)).1 *
        (bruhatRep σ hr' hr hadm)⁻¹ := by rfl

/-- Intertwining identity `w⁻¹ · ι_w(u₀) = leviEmbed(1, u₀) · w⁻¹` for `bruhatUnipotentEmbed`. -/
theorem bruhatRep_inv_mul_bruhatUnipotentEmbed (σ : K →+* K) (hσ : Function.Involutive σ)
    {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n) (hadm : IsAdmissibleDoubleCoset n r' r k t)
    (u₀ : unipotentRadical σ (inducedParabolicRank_le hadm)) :
    (bruhatRep σ hr' hr hadm)⁻¹ * (bruhatUnipotentEmbed σ hσ hr' hr hadm u₀).1.1 =
      (leviEmbed σ hσ hr (1, u₀.1.1)).1 * (bruhatRep σ hr' hr hadm)⁻¹ := by
  rw [bruhatUnipotentEmbed_val]; group

/-- The Bruhat unipotent embedding `U_{r'-k-t}^{(n-r)} →* U_{r'}` is injective. -/
theorem bruhatUnipotentEmbed_injective (σ : K →+* K) (hσ : Function.Involutive σ)
    {n r' r k t : ℕ} (hr' : r' ≤ n) (hr : r ≤ n) (hadm : IsAdmissibleDoubleCoset n r' r k t) :
    Function.Injective (bruhatUnipotentEmbed σ hσ hr' hr hadm) := by
  intro u₁ u₂ h
  have h1 : (bruhatUnipotentEmbed σ hσ hr' hr hadm u₁).1.1 =
      (bruhatUnipotentEmbed σ hσ hr' hr hadm u₂).1.1 := congrArg (fun x ↦ x.1.1) h
  rw [bruhatUnipotentEmbed_val, bruhatUnipotentEmbed_val] at h1
  have h2 : (leviEmbed σ hσ hr (1, u₁.1.1)).1 = (leviEmbed σ hσ hr (1, u₂.1.1)).1 :=
    mul_left_cancel (mul_right_cancel h1)
  have h3 := congrArg Prod.snd (leviEmbed_injective σ hσ hr (Subtype.ext h2))
  exact Subtype.ext (Subtype.ext h3)

/-- The intermediate Klingen Weyl element `w_mid` (`2 ≤ n`) is an involution: `w_mid⁻¹ = w_mid`. -/
theorem klingenWeylMid_inv (σ : K →+* K) {n : ℕ} (hn : 2 ≤ n) :
    (klingenWeylMid σ hn)⁻¹ = klingenWeylMid σ hn := by
  have hadm : IsAdmissibleDoubleCoset n 1 1 0 0 :=
    isAdmissibleDoubleCoset_iff.mpr ⟨by omega, by omega, by omega⟩
  set π := bruhatPerm (by omega : 1 ≤ n) (by omega : 1 ≤ n) hadm
  have hπ_lt : ∀ i : Fin (2 * n), i.1 < n → (π i).1 =
      if i.1 = 0 then 1 else if i.1 = 1 then 0 else i.1 := fun i hi ↦ by
    have h := bruhatPerm_apply_lt_n (by omega : 1 ≤ n) (by omega : 1 ≤ n) hadm i hi
    change (π i).1 = _ at h
    split_ifs at h ⊢ <;> omega
  have hπ_inv : ∀ i : Fin (2 * n), π (π i) = i := fun i ↦ by
    by_cases hi : i.1 < n
    · have h1 := hπ_lt i hi
      have hi1 : (π i).1 < n := by split_ifs at h1 <;> omega
      have h2 := hπ_lt (π i) hi1
      exact Fin.ext (by split_ifs at h1 h2 <;> omega)
    · have hrev : i.rev.1 < n := by rw [Fin.val_rev]; omega
      have h1 := hπ_lt i.rev hrev
      have hlt1 : (π i.rev).1 < n := by split_ifs at h1 <;> omega
      have h2 := hπ_lt (π i.rev) hlt1
      have h4 : π (π i.rev) = i.rev := Fin.ext (by split_ifs at h1 h2 <;> omega)
      have hrev1 : π i.rev = (π i).rev := bruhatPerm_rev _ _ hadm i
      have hrev2 : π (π i).rev = (π (π i)).rev := bruhatPerm_rev _ _ hadm (π i)
      rw [hrev1, hrev2] at h4
      simpa [Fin.rev_rev] using congrArg Fin.rev h4
  have hsign : ∀ i : Fin (2 * n),
      (if i.1 < n then (1 : K) else if (π i).1 < n then -1 else 1) = 1 := fun i ↦ by
    by_cases hi : i.1 < n
    · simp [hi]
    · have hrev : i.rev.1 < n := by rw [Fin.val_rev]; omega
      have h1 := hπ_lt i.rev hrev
      have hlt : (π i.rev).1 < n := by split_ifs at h1 <;> omega
      have hrev1 : π i.rev = (π i).rev := bruhatPerm_rev _ _ hadm i
      have hv := congrArg Fin.val hrev1
      rw [Fin.val_rev] at hv
      have hge : ¬ (π i).1 < n := by omega
      simp [hi, hge]
  apply Subtype.ext; apply Units.ext; ext i j
  rw [klingenWeylMid_def, bruhatRep_def, signedPermUnitary_inv_val_apply,
    signedPermUnitary_val_apply]
  change (if j = π i then _ else 0) = (if i = π j then _ else 0)
  rw [hsign i, hsign j]
  have heq : (j = π i) ↔ (i = π j) :=
    ⟨by rintro rfl; exact (hπ_inv i).symm, by rintro rfl; exact (hπ_inv j).symm⟩
  simp [heq]

/-- Rank-1 middle-cell specialization (`r' = r = 1`, `2 ≤ n`): conjugating `leviEmbed(1, u₀)` by
`klingenWeylMid` lands in the unipotent radical `U_1 ≤ Q_1` of `U(n, n)`. -/
theorem klingenWeylMid_conj_leviEmbed_unipotent_mem (σ : K →+* K) (hσ : Function.Involutive σ)
    {n : ℕ} (hn : 2 ≤ n) (u₀ : unipotentRadical σ (show 1 ≤ n - 1 by omega)) :
    ∃ hq : klingenWeylMid σ hn * (leviEmbed σ hσ (by omega : 1 ≤ n) (1, u₀.1.1)).1 *
        (klingenWeylMid σ hn)⁻¹ ∈ klingenParabolic σ n 1 (by omega),
      ⟨klingenWeylMid σ hn * (leviEmbed σ hσ (by omega : 1 ≤ n) (1, u₀.1.1)).1 *
        (klingenWeylMid σ hn)⁻¹, hq⟩ ∈ unipotentRadical σ (by omega : 1 ≤ n) := by
  have hadm : IsAdmissibleDoubleCoset n 1 1 0 0 :=
    isAdmissibleDoubleCoset_iff.mpr ⟨by omega, by omega, by omega⟩
  have h := bruhatRep_conj_leviEmbed_unipotent_mem σ hσ (by omega : 1 ≤ n) (by omega : 1 ≤ n)
    hadm u₀
  rwa [← klingenWeylMid_def] at h

/-- The canonical rank-1 middle-cell unipotent embedding `U_1^{(n-1)} →* U_1^{(n)}` (`2 ≤ n`). -/
noncomputable def klingenWeylMidUnipotentEmbed (σ : K →+* K) (hσ : Function.Involutive σ)
    {n : ℕ} (hn : 2 ≤ n) :
    unipotentRadical σ (show 1 ≤ n - 1 by omega) →* unipotentRadical σ (by omega : 1 ≤ n) :=
  bruhatUnipotentEmbed σ hσ (by omega : 1 ≤ n) (by omega : 1 ≤ n) (k := 0) (t := 0)
    (isAdmissibleDoubleCoset_iff.mpr ⟨by omega, by omega, by omega⟩)

@[simp] theorem klingenWeylMidUnipotentEmbed_val (σ : K →+* K) (hσ : Function.Involutive σ)
    {n : ℕ} (hn : 2 ≤ n) (u₀ : unipotentRadical σ (show 1 ≤ n - 1 by omega)) :
    (klingenWeylMidUnipotentEmbed σ hσ hn u₀).1.1 =
      klingenWeylMid σ hn * (leviEmbed σ hσ (by omega : 1 ≤ n) (1, u₀.1.1)).1 *
        (klingenWeylMid σ hn)⁻¹ := by
  have hadm : IsAdmissibleDoubleCoset n 1 1 0 0 :=
    isAdmissibleDoubleCoset_iff.mpr ⟨by omega, by omega, by omega⟩
  exact (bruhatUnipotentEmbed_val σ hσ (by omega : 1 ≤ n) (by omega : 1 ≤ n) hadm u₀).trans
    (by rw [← klingenWeylMid_def])

/-- Exact intertwining relation `w_mid · ι_{w_mid}(u₀) = leviEmbed(1, u₀) · w_mid`. -/
theorem klingenWeylMid_mul_unipotentEmbed (σ : K →+* K) (hσ : Function.Involutive σ)
    {n : ℕ} (hn : 2 ≤ n) (u₀ : unipotentRadical σ (show 1 ≤ n - 1 by omega)) :
    klingenWeylMid σ hn * (klingenWeylMidUnipotentEmbed σ hσ hn u₀).1.1 =
      (leviEmbed σ hσ (by omega : 1 ≤ n) (1, u₀.1.1)).1 * klingenWeylMid σ hn := by
  have hsq : klingenWeylMid σ hn * klingenWeylMid σ hn = 1 := by
    nth_rw 1 [← klingenWeylMid_inv σ hn]
    exact inv_mul_cancel (klingenWeylMid σ hn)
  rw [klingenWeylMidUnipotentEmbed_val, ← mul_assoc, ← mul_assoc, hsq, one_mul,
    klingenWeylMid_inv]

theorem klingenWeylMidUnipotentEmbed_injective (σ : K →+* K) (hσ : Function.Involutive σ)
    {n : ℕ} (hn : 2 ≤ n) : Function.Injective (klingenWeylMidUnipotentEmbed σ hσ hn) :=
  bruhatUnipotentEmbed_injective σ hσ (by omega : 1 ≤ n) (by omega : 1 ≤ n)
    (isAdmissibleDoubleCoset_iff.mpr ⟨by omega, by omega, by omega⟩)

/-- Conjugation of `U_r` by any element `q ∈ Q_r` preserves `U_r` (`U_r ◁ Q_r`). -/
theorem klingenParabolic_conj_unipotent_mem {σ : K →+* K} {n r : ℕ} (hr : r ≤ n)
    (q : klingenParabolic σ n r hr) (u : unipotentRadical σ hr) :
    q⁻¹ * u.1 * q ∈ unipotentRadical σ hr := by
  suffices h : q⁻¹ * u.1 * q ∈ (leviProj σ hr).ker by rwa [← unipotentRadical_def] at h
  have hu : leviProj σ hr u.1 = 1 := by
    have hmem : u.1 ∈ (leviProj σ hr).ker := by rw [← unipotentRadical_def]; exact u.2
    exact MonoidHom.mem_ker.mp hmem
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hu, mul_one, inv_mul_cancel]

/-- Conjugation by `q ∈ Q_r` as a group automorphism `u ↦ q⁻¹ u q` of `U_r`. -/
noncomputable def unipotentConj {σ : K →+* K} {n r : ℕ} (hr : r ≤ n)
    (q : klingenParabolic σ n r hr) (u : unipotentRadical σ hr) : unipotentRadical σ hr :=
  ⟨q⁻¹ * u.1 * q, klingenParabolic_conj_unipotent_mem hr q u⟩

@[simp] theorem unipotentConj_val {σ : K →+* K} {n r : ℕ} (hr : r ≤ n)
    (q : klingenParabolic σ n r hr) (u : unipotentRadical σ hr) :
    (unipotentConj hr q u).1.1 = q.1⁻¹ * u.1.1 * q.1 := by rfl

end BruhatUnipotentConj
end InducedUnipotent

/-! ### 2. Klingen Induction Weights, Cuspidality, Constant Terms, and Intertwining Operators -/
section InductionOperators
variable {K : Type*} [CommRing K]

private theorem ofReal_pow_cpow {x : ℝ} (hx : 0 < x) (k : ℕ) (z : ℂ) :
    ((x ^ k : ℝ) : ℂ) ^ z = (x : ℂ) ^ ((k : ℂ) * z) := by
  rw [Complex.ofReal_pow, ← Complex.cpow_natCast, Complex.cpow_mul]
  · rw [← Complex.ofReal_log (le_of_lt hx), ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_im]
    exact neg_lt_zero.mpr Real.pi_pos
  · rw [← Complex.ofReal_log (le_of_lt hx), ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      Complex.ofReal_im]
    exact le_of_lt Real.pi_pos

/-- The Klingen parabolic induction weight `|N(det a)|^{s + (2n - r)/2}` on `GL_r(K)`. -/
noncomputable def klingenWeight (n r : ℕ) (absNorm : K → ℝ) (s : ℂ) (a : GL (Fin r) K) : ℂ :=
  (absNorm (a.det : K) : ℂ) ^ (s + ((2 * n - r : ℕ) : ℂ) / 2)

theorem klingenWeight_def (n r : ℕ) (absNorm : K → ℝ) (s : ℂ) (a : GL (Fin r) K) :
    klingenWeight n r absNorm s a =
      (absNorm (a.det : K) : ℂ) ^ (s + ((2 * n - r : ℕ) : ℂ) / 2) := by rfl

theorem klingenWeight_one (n r : ℕ) {absNorm : K → ℝ} (h1 : absNorm 1 = 1) (s : ℂ) :
    klingenWeight n r absNorm s (1 : GL (Fin r) K) = 1 := by
  rw [klingenWeight_def, map_one, Units.val_one, h1, Complex.ofReal_one, Complex.one_cpow]

theorem klingenWeight_mul (n r : ℕ) {absNorm : K → ℝ}
    (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y)
    (hnonneg : ∀ x, 0 ≤ absNorm x) (s : ℂ) (a b : GL (Fin r) K) :
    klingenWeight n r absNorm s (a * b) =
      klingenWeight n r absNorm s a * klingenWeight n r absNorm s b := by
  rw [klingenWeight_def, klingenWeight_def, klingenWeight_def, map_mul, Units.val_mul, hmul,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (hnonneg _) (hnonneg _)]

/-- Division-free modular character relation:
`klingenWeight n r absNorm s a = |N(det a)|^s · δ_{Q_r}(a, h)^{1/2}`. -/
theorem klingenWeight_eq_rpow_mul_modChar_half {σ : K →+* K} (hσ : Function.Involutive σ)
    {n r : ℕ} (hr : r ≤ n) {absNorm : K → ℝ} (hpos : ∀ x : Kˣ, 0 < absNorm (x : K))
    (s : ℂ) (a : GL (Fin r) K) (h : splitUnitaryGroup σ (n - r)) :
    klingenWeight n r absNorm s a =
      (absNorm (a.det : K) : ℂ) ^ s *
        (klingenModChar hr absNorm (leviEmbed σ hσ hr (a, h)) : ℂ) ^ ((1 / 2 : ℂ)) := by
  have hx : 0 < absNorm (a.det : K) := hpos a.det
  have hne : (absNorm (a.det : K) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  rw [klingenWeight_def, klingenModChar_leviEmbed, ofReal_pow_cpow hx, Complex.cpow_add _ _ hne]
  congr 2; ring

/-- Modular character power relation when `0 < 2 * n - r`:
`klingenWeight n r absNorm s a = δ_{Q_r}(a, h)^{s / (2n - r) + 1/2}`. -/
theorem klingenWeight_eq_modChar_rpow {σ : K →+* K} (hσ : Function.Involutive σ)
    {n r : ℕ} (hr : r ≤ n) (hnr : 0 < 2 * n - r) {absNorm : K → ℝ}
    (hpos : ∀ x : Kˣ, 0 < absNorm (x : K)) (s : ℂ) (a : GL (Fin r) K)
    (h : splitUnitaryGroup σ (n - r)) :
    klingenWeight n r absNorm s a =
      (klingenModChar hr absNorm (leviEmbed σ hσ hr (a, h)) : ℂ) ^
        (s / ((2 * n - r : ℕ) : ℂ) + (1 / 2 : ℂ)) := by
  have hne_nr : ((2 * n - r : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [klingenWeight_def, klingenModChar_leviEmbed, ofReal_pow_cpow (hpos a.det)]
  congr 1; field_simp [hne_nr]

/-- Determinant norm of `a^♯ = A_r (a⁻¹)^* A_r` under a `σ`-invariant multiplicative norm:
`absNorm (det (a^♯)) = (absNorm (det a))⁻¹`. -/
theorem absNorm_det_antiDiagStarInv {σ : K →+* K} {r : ℕ} {absNorm : K → ℝ}
    (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y) (h1 : absNorm 1 = 1)
    (hσNorm : ∀ x, absNorm (σ x) = absNorm x) (a : GL (Fin r) K) :
    absNorm (antiDiagStarInv σ a).det = (absNorm (a.det : K))⁻¹ := by
  have hdetA : (antiDiagMat K r).det * (antiDiagMat K r).det = 1 := by
    rw [← Matrix.det_mul, antiDiagMat_mul_self, Matrix.det_one]
  have hmap : (a.inv.map σ).det = σ a.inv.det := (RingHom.map_det σ a.inv).symm
  have hdet : (antiDiagStarInv σ a).det = σ a.inv.det := by
    rw [antiDiagStarInv_def, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdetA, one_mul,
      starMat_def, Matrix.det_transpose, hmap]
  have hprod : absNorm (a.det : K) * absNorm a.inv.det = 1 := by
    rw [← hmul]; change absNorm (a.val.det * a.inv.det) = 1
    rw [← Matrix.det_mul, a.val_inv, Matrix.det_one, h1]
  rw [hdet, hσNorm]; exact eq_inv_of_mul_eq_one_right hprod

/-- Exact exponent reflection under `w_1` for `r = 1`:
`δ_{Q_1}(a, h) · klingenWeight n 1 absNorm s a^♯ = klingenWeight n 1 absNorm (-s) a`. -/
theorem modChar_mul_klingenWeight_antiDiagStarInv {σ : K →+* K} (hσ : Function.Involutive σ)
    {n : ℕ} (hn : 1 ≤ n) {absNorm : K → ℝ}
    (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y) (h1 : absNorm 1 = 1)
    (hpos : ∀ x : Kˣ, 0 < absNorm (x : K)) (hσNorm : ∀ x, absNorm (σ x) = absNorm x)
    (s : ℂ) (a : GL (Fin 1) K) (h : splitUnitaryGroup σ (n - 1)) :
    let aSharp : GL (Fin 1) K :=
      ⟨antiDiagStarInv σ a, antiDiagMat K 1 * starMat σ a.val * antiDiagMat K 1,
        antiDiagStarInv_mul_star σ a, mul_eq_one_comm.mp (antiDiagStarInv_mul_star σ a)⟩
    (klingenModChar hn absNorm (leviEmbed σ hσ hn (a, h)) : ℂ) *
        klingenWeight n 1 absNorm s aSharp = klingenWeight n 1 absNorm (-s) a := by
  intro aSharp
  have hx : 0 < absNorm (a.det : K) := hpos a.det
  have hne : (absNorm (a.det : K) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  have hdet_eq : (aSharp.det : K) = (antiDiagStarInv σ a).det := rfl
  rw [klingenModChar_leviEmbed, klingenWeight_def, klingenWeight_def, hdet_eq,
    absNorm_det_antiDiagStarInv hmul h1 hσNorm a, Complex.ofReal_pow, ← Complex.cpow_natCast,
    Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
  have harg : ((absNorm (a.det : K) : ℂ)).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (le_of_lt hx)]; exact Real.pi_ne_zero.symm
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h harg, ← Complex.cpow_neg,
    ← Complex.cpow_add _ _ hne]
  congr 1; ring

/-- A function `φ : U(m, m) → ℂ` is cuspidal with respect to a family of measures `μU` on the
unipotent radicals `U_d` (`d ≤ m`) if its constant term along every proper maximal parabolic
`Q_d` (`1 ≤ d ≤ m`) vanishes identically. -/
def IsCuspidalUnitary {σ : K →+* K} {m : ℕ}
    {mU : ∀ (d : ℕ) (hd : d ≤ m), MeasurableSpace (unipotentRadical σ hd)}
    (μU : ∀ (d : ℕ) (hd : d ≤ m), @Measure (unipotentRadical σ hd) (mU d hd))
    (φ : splitUnitaryGroup σ m → ℂ) : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ (hdm : d ≤ m) (h : splitUnitaryGroup σ m),
    ∫ u₀, φ (u₀.1.1 * h) ∂(μU d hdm) = 0

@[grind =] theorem isCuspidalUnitary_iff {σ : K →+* K} {m : ℕ}
    {mU : ∀ (d : ℕ) (hd : d ≤ m), MeasurableSpace (unipotentRadical σ hd)}
    (μU : ∀ (d : ℕ) (hd : d ≤ m), @Measure (unipotentRadical σ hd) (mU d hd))
    (φ : splitUnitaryGroup σ m → ℂ) :
    IsCuspidalUnitary μU φ ↔
      ∀ (d : ℕ), 1 ≤ d → ∀ (hdm : d ≤ m) (h : splitUnitaryGroup σ m),
        ∫ u₀, φ (u₀.1.1 * h) ∂(μU d hdm) = 0 := by rfl

theorem isCuspidalUnitary_zero {σ : K →+* K} {m : ℕ}
    {mU : ∀ (d : ℕ) (hd : d ≤ m), MeasurableSpace (unipotentRadical σ hd)}
    (μU : ∀ (d : ℕ) (hd : d ≤ m), @Measure (unipotentRadical σ hd) (mU d hd)) :
    IsCuspidalUnitary μU (0 : splitUnitaryGroup σ m → ℂ) := fun _ _ _ _ ↦ by simp

theorem isCuspidalUnitary_smul {σ : K →+* K} {m : ℕ}
    {mU : ∀ (d : ℕ) (hd : d ≤ m), MeasurableSpace (unipotentRadical σ hd)}
    (μU : ∀ (d : ℕ) (hd : d ≤ m), @Measure (unipotentRadical σ hd) (mU d hd))
    (c : ℂ) {φ : splitUnitaryGroup σ m → ℂ} (hφ : IsCuspidalUnitary μU φ) :
    IsCuspidalUnitary μU (fun h ↦ c * φ h) := fun d hd1 hdm h ↦ by
  rw [integral_const_mul, hφ d hd1 hdm h, mul_zero]

theorem isCuspidalUnitary_right_translate {σ : K →+* K} {m : ℕ}
    {mU : ∀ (d : ℕ) (hd : d ≤ m), MeasurableSpace (unipotentRadical σ hd)}
    (μU : ∀ (d : ℕ) (hd : d ≤ m), @Measure (unipotentRadical σ hd) (mU d hd))
    {φ : splitUnitaryGroup σ m → ℂ} (hφ : IsCuspidalUnitary μU φ)
    (h₀ : splitUnitaryGroup σ m) : IsCuspidalUnitary μU (fun h ↦ φ (h * h₀)) := fun d hd1 hdm h ↦ by
  simpa [mul_assoc] using hφ d hd1 hdm (h * h₀)

/-- On `U(0, 0)`, every function is vacuously cuspidal because there are no proper maximal
parabolics `1 ≤ d ≤ 0`. -/
theorem isCuspidalUnitary_zero_rank {σ : K →+* K}
    {mU : ∀ (d : ℕ) (hd : d ≤ 0), MeasurableSpace (unipotentRadical σ hd)}
    (μU : ∀ (d : ℕ) (hd : d ≤ 0), @Measure (unipotentRadical σ hd) (mU d hd))
    (φ : splitUnitaryGroup σ 0 → ℂ) : IsCuspidalUnitary μU φ := fun _ hd1 hdm ↦ by omega

/-- A family `f : ℂ → U(n, n) → ℂ` is a Klingen parabolically induced section from a character
`χ : GL_r(K) →* ℂˣ`, norm `absNorm : K → ℝ`, and cuspidal representations on `U(n - r, n - r)`
if it is left `U_r`-invariant, left `GL_r(K)`-equivariant with weight
`χ(a) · |N(det a)|^{s + (2n-r)/2}`, and every `U(n - r, n - r)` slice
`h ↦ f s (leviEmbed(1, h) · g)` is cuspidal. -/
structure IsKlingenInducedSection {σ : K →+* K} (hσ : Function.Involutive σ)
    {n r : ℕ} (hr : r ≤ n)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - r), MeasurableSpace (unipotentRadical σ hd)}
    (μU : ∀ (d : ℕ) (hd : d ≤ n - r), @Measure (unipotentRadical σ hd) (mU d hd))
    (χ : GL (Fin r) K →* ℂˣ) (absNorm : K → ℝ)
    (f : ℂ → splitUnitaryGroup σ n → ℂ) : Prop where
  /-- Left invariance under the unipotent radical `U_r`. -/
  left_unipotent_inv : ∀ (s : ℂ) (u : unipotentRadical σ hr) (g : splitUnitaryGroup σ n),
    f s (u.1.1 * g) = f s g
  /-- Left `GL_r(K)`-equivariance with normalized induction weight. -/
  left_gl_equiv : ∀ (s : ℂ) (a : GL (Fin r) K) (g : splitUnitaryGroup σ n),
    f s ((leviEmbed σ hσ hr (a, 1)).1 * g) =
      (χ a : ℂ) * klingenWeight n r absNorm s a * f s g
  /-- Cuspidality of every `U(n - r, n - r)` Levi slice. -/
  cuspidal_slice : ∀ (s : ℂ) (g : splitUnitaryGroup σ n),
    IsCuspidalUnitary μU (fun h ↦ f s ((leviEmbed σ hσ hr (1, h)).1 * g))

/-- Combined Levi-unipotent equivariance of a Klingen induced section:
`f s (leviEmbed(a, h) · u · g) = χ(a) · |N(det a)|^{s + (2n-r)/2} · f s (leviEmbed(1, h) · g)`. -/
theorem IsKlingenInducedSection.left_levi_unipotent {σ : K →+* K} {hσ : Function.Involutive σ}
    {n r : ℕ} {hr : r ≤ n}
    {mU : ∀ (d : ℕ) (hd : d ≤ n - r), MeasurableSpace (unipotentRadical σ hd)}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - r), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin r) K →* ℂˣ} {absNorm : K → ℝ} {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ hr μU χ absNorm f)
    (s : ℂ) (a : GL (Fin r) K) (h : splitUnitaryGroup σ (n - r))
    (u : unipotentRadical σ hr) (g : splitUnitaryGroup σ n) :
    f s ((leviEmbed σ hσ hr (a, h)).1 * u.1.1 * g) =
      (χ a : ℂ) * klingenWeight n r absNorm s a * f s ((leviEmbed σ hσ hr (1, h)).1 * g) := by
  set m := leviEmbed σ hσ hr (a, h)
  set u' : unipotentRadical σ hr := unipotentConj hr m⁻¹ u
  have hsplit : (leviEmbed σ hσ hr (a, 1)).1 * (leviEmbed σ hσ hr (1, h)).1 = m.1 := by
    rw [← Subgroup.coe_mul, ← map_mul]; simp [m]
  have hmul : m.1 * u.1.1 * g = u'.1.1 * ((leviEmbed σ hσ hr (a, 1)).1 *
      ((leviEmbed σ hσ hr (1, h)).1 * g)) := by
    rw [unipotentConj_val, Subgroup.coe_inv, inv_inv, ← mul_assoc (leviEmbed σ hσ hr (a, 1)).1,
      hsplit]
    group
  rw [hmul, hf.left_unipotent_inv, hf.left_gl_equiv]

/-- The constant term of `F : U(n, n) → ℂ` along the maximal parabolic `Q_{r'}` with respect to a
measure `μ` on `U_{r'}`: `F_{Q_{r'}}(g) = ∫_{U_{r'}} F(u' g) dμ(u')`. -/
noncomputable def klingenConstantTerm {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (F : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) : ℂ :=
  ∫ u', F (u'.1.1 * g) ∂μ

theorem klingenConstantTerm_def {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (F : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) :
    klingenConstantTerm μ F g = ∫ u', F (u'.1.1 * g) ∂μ := by rfl

@[simp] theorem klingenConstantTerm_zero {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (g : splitUnitaryGroup σ n) :
    klingenConstantTerm μ (0 : splitUnitaryGroup σ n → ℂ) g = 0 := by simp [klingenConstantTerm_def]

theorem klingenConstantTerm_add {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    {F G : splitUnitaryGroup σ n → ℂ} {g : splitUnitaryGroup σ n}
    (hF : Integrable (fun u' : unipotentRadical σ hr' ↦ F (u'.1.1 * g)) μ)
    (hG : Integrable (fun u' : unipotentRadical σ hr' ↦ G (u'.1.1 * g)) μ) :
    klingenConstantTerm μ (fun x ↦ F x + G x) g =
      klingenConstantTerm μ F g + klingenConstantTerm μ G g := by
  rw [klingenConstantTerm_def, klingenConstantTerm_def, klingenConstantTerm_def, integral_add hF hG]

theorem klingenConstantTerm_smul {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (c : ℂ) (F : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) :
    klingenConstantTerm μ (fun x ↦ c * F x) g = c * klingenConstantTerm μ F g := by
  rw [klingenConstantTerm_def, klingenConstantTerm_def, integral_const_mul]

theorem klingenConstantTerm_congr {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    {F G : splitUnitaryGroup σ n → ℂ} {g : splitUnitaryGroup σ n}
    (h : ∀ u' : unipotentRadical σ hr', F (u'.1.1 * g) = G (u'.1.1 * g)) :
    klingenConstantTerm μ F g = klingenConstantTerm μ G g :=
  integral_congr_ae (Filter.Eventually.of_forall h)

private theorem integrable_sum {α ι : Type*} {mα : MeasurableSpace α} {μ : @Measure α mα}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem klingenConstantTerm_finset_sum {ι : Type*} {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (s : Finset ι) (F : ι → splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n)
    (hint : ∀ i ∈ s, Integrable (fun u' : unipotentRadical σ hr' ↦ F i (u'.1.1 * g)) μ) :
    klingenConstantTerm μ (fun x ↦ ∑ i ∈ s, F i x) g = ∑ i ∈ s, klingenConstantTerm μ (F i) g := by
  classical
  induction s using Finset.induction with
  | empty => simp [klingenConstantTerm_def]
  | insert a s ha ih =>
    have hint_a := hint a (Finset.mem_insert_self a s)
    have hint_s : Integrable (fun u' : unipotentRadical σ hr' ↦ ∑ i ∈ s, F i (u'.1.1 * g)) μ :=
      integrable_sum s fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    have hsum : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x :=
      funext fun x ↦ Finset.sum_insert ha
    rw [hsum, klingenConstantTerm_add μ hint_a hint_s, Finset.sum_insert ha,
      ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)]

/-- On a probability measure `μ` on `U_{r'}`, the constant term of a left `U_{r'}`-invariant
function equals the function itself. -/
theorem klingenConstantTerm_of_left_unipotent_inv {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    [IsProbabilityMeasure μ] {F : splitUnitaryGroup σ n → ℂ} {g : splitUnitaryGroup σ n}
    (hinv : ∀ u' : unipotentRadical σ hr', F (u'.1.1 * g) = F g) :
    klingenConstantTerm μ F g = F g := by
  rw [klingenConstantTerm_def,
    show (fun u' : unipotentRadical σ hr' ↦ F (u'.1.1 * g)) = fun _ ↦ F g from funext hinv,
    integral_const, probReal_univ, one_smul]

/-- The Klingen intertwining operator `(M_w f)(g) = ∫_{U_{r'}} f(w u' g) dμ(u')` for `w ∈ U(n, n)`
and measure `μ` on `U_{r'}`. -/
noncomputable def klingenIntertwiningOp {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (w : splitUnitaryGroup σ n) (f : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) : ℂ :=
  ∫ u', f (w * u'.1.1 * g) ∂μ

theorem klingenIntertwiningOp_def {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (w : splitUnitaryGroup σ n) (f : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) :
    klingenIntertwiningOp μ w f g = ∫ u', f (w * u'.1.1 * g) ∂μ := by rfl

@[simp] theorem klingenIntertwiningOp_zero {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (w : splitUnitaryGroup σ n) (g : splitUnitaryGroup σ n) :
    klingenIntertwiningOp μ w (0 : splitUnitaryGroup σ n → ℂ) g = 0 := by
  simp [klingenIntertwiningOp_def]

theorem klingenIntertwiningOp_add {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (w : splitUnitaryGroup σ n) {f₁ f₂ : splitUnitaryGroup σ n → ℂ} {g : splitUnitaryGroup σ n}
    (hf₁ : Integrable (fun u' : unipotentRadical σ hr' ↦ f₁ (w * u'.1.1 * g)) μ)
    (hf₂ : Integrable (fun u' : unipotentRadical σ hr' ↦ f₂ (w * u'.1.1 * g)) μ) :
    klingenIntertwiningOp μ w (fun x ↦ f₁ x + f₂ x) g =
      klingenIntertwiningOp μ w f₁ g + klingenIntertwiningOp μ w f₂ g := by
  rw [klingenIntertwiningOp_def, klingenIntertwiningOp_def, klingenIntertwiningOp_def,
    integral_add hf₁ hf₂]

theorem klingenIntertwiningOp_smul {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (w : splitUnitaryGroup σ n) (c : ℂ) (f : splitUnitaryGroup σ n → ℂ)
    (g : splitUnitaryGroup σ n) :
    klingenIntertwiningOp μ w (fun x ↦ c * f x) g = c * klingenIntertwiningOp μ w f g := by
  rw [klingenIntertwiningOp_def, klingenIntertwiningOp_def, integral_const_mul]

theorem klingenIntertwiningOp_congr {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (w : splitUnitaryGroup σ n) {f₁ f₂ : splitUnitaryGroup σ n → ℂ} {g : splitUnitaryGroup σ n}
    (h : ∀ u' : unipotentRadical σ hr', f₁ (w * u'.1.1 * g) = f₂ (w * u'.1.1 * g)) :
    klingenIntertwiningOp μ w f₁ g = klingenIntertwiningOp μ w f₂ g :=
  integral_congr_ae (Filter.Eventually.of_forall h)

theorem klingenIntertwiningOp_one_eq_constantTerm {σ : K →+* K} {n r' : ℕ} {hr' : r' ≤ n}
    {mU : MeasurableSpace (unipotentRadical σ hr')} (μ : @Measure (unipotentRadical σ hr') mU)
    (f : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) :
    klingenIntertwiningOp μ 1 f g = klingenConstantTerm μ f g := by
  simp [klingenIntertwiningOp_def, klingenConstantTerm_def]

end InductionOperators

/-! ### 3. Cuspidal Vanishing of Bruhat Cells, Constant Terms for `r' > r`, and Rank-1 Reduction -/
section ConstantTermUnfolding
universe v
variable {K : Type*} [CommRing K]

/-- Inner-fiber cuspidal vanishing: if `ι : U_d^{(n-r)} →* U_{r'}` (`1 ≤ d ≤ n - r`) intertwines
`w` via `w · ι(u₀) = leviEmbed(1, u₀) · w`, then for any Klingen induced section `f` and any base
point `x ∈ U_{r'}`, the fiber integral over `U_d^{(n-r)}` vanishes identically. -/
theorem innerFiber_integral_eq_zero_of_cuspidal {σ : K →+* K} {hσ : Function.Involutive σ}
    {n r' r d : ℕ} {hr' : r' ≤ n} {hr : r ≤ n} (hd1 : 1 ≤ d) (hd : d ≤ n - r)
    {mU : ∀ (d' : ℕ) (hd' : d' ≤ n - r), MeasurableSpace (unipotentRadical σ hd')}
    {μU : ∀ (d' : ℕ) (hd' : d' ≤ n - r), @Measure (unipotentRadical σ hd') (mU d' hd')}
    {χ : GL (Fin r) K →* ℂˣ} {absNorm : K → ℝ} {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ hr μU χ absNorm f)
    (w : splitUnitaryGroup σ n) (ι : unipotentRadical σ hd →* unipotentRadical σ hr')
    (hinter : ∀ u₀ : unipotentRadical σ hd, w * (ι u₀).1.1 = (leviEmbed σ hσ hr (1, u₀.1.1)).1 * w)
    (s : ℂ) (x : unipotentRadical σ hr') (g : splitUnitaryGroup σ n) :
    ∫ u₀, f s (w * ((ι u₀).1.1 * x.1.1) * g) ∂(μU d hd) = 0 := by
  have hrewrite : (fun u₀ : unipotentRadical σ hd ↦ f s (w * ((ι u₀).1.1 * x.1.1) * g)) =
      fun u₀ ↦ f s ((leviEmbed σ hσ hr (1, u₀.1.1 * 1)).1 * (w * x.1.1 * g)) := by
    ext u₀; rw [mul_one, ← mul_assoc w, hinter u₀]; simp [mul_assoc]
  rw [hrewrite]; exact hf.cuspidal_slice s (w * x.1.1 * g) d hd1 hd 1

/-- Exact Bruhat-cell vanishing under disintegration along `bruhatUnipotentEmbed`: whenever
`1 ≤ r' - k - t` and the Bruhat-cell integral over `U_{r'}` disintegrates into fiber integrals
over `bruhatUnipotentEmbed(U_{r'-k-t}^{(n-r)})`, the entire Bruhat-cell integral vanishes. -/
theorem bruhatCell_integral_eq_zero_of_cuspidal {σ : K →+* K} {hσ : Function.Involutive σ}
    {n r' r k t : ℕ} {hr' : r' ≤ n} {hr : r ≤ n} (hadm : IsAdmissibleDoubleCoset n r' r k t)
    (hd1 : 1 ≤ inducedParabolicRank r' k t)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - r), MeasurableSpace (unipotentRadical σ hd)}
    {mU' : MeasurableSpace (unipotentRadical σ hr')}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - r), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin r) K →* ℂˣ} {absNorm : K → ℝ} {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ hr μU χ absNorm f)
    {X : Type*} {mX : MeasurableSpace X} (μ' : @Measure (unipotentRadical σ hr') mU')
    (ν : @Measure X mX) (sec : X → unipotentRadical σ hr') (s : ℂ) (g : splitUnitaryGroup σ n)
    (hdisint : ∫ u', f s ((bruhatRep σ hr' hr hadm)⁻¹ * u'.1.1 * g) ∂μ' =
      ∫ x, (∫ u₀, f s ((bruhatRep σ hr' hr hadm)⁻¹ *
          ((bruhatUnipotentEmbed σ hσ hr' hr hadm u₀).1.1 * (sec x).1.1) * g)
        ∂(μU (inducedParabolicRank r' k t) (inducedParabolicRank_le hadm))) ∂ν) :
    ∫ u', f s ((bruhatRep σ hr' hr hadm)⁻¹ * u'.1.1 * g) ∂μ' = 0 := by
  rw [hdisint]
  have hzero : ∀ x : X, ∫ u₀, f s ((bruhatRep σ hr' hr hadm)⁻¹ *
        ((bruhatUnipotentEmbed σ hσ hr' hr hadm u₀).1.1 * (sec x).1.1) * g)
      ∂(μU (inducedParabolicRank r' k t) (inducedParabolicRank_le hadm)) = 0 := fun x ↦
    innerFiber_integral_eq_zero_of_cuspidal hd1 (inducedParabolicRank_le hadm) hf
      (bruhatRep σ hr' hr hadm)⁻¹ (bruhatUnipotentEmbed σ hσ hr' hr hadm)
      (bruhatRep_inv_mul_bruhatUnipotentEmbed σ hσ hr' hr hadm) s (sec x) g
  simp_rw [hzero]; exact integral_zero X ℂ

/-- Rank-1 middle-cell cuspidal vanishing (`r' = r = 1`, `2 ≤ n`): whenever the middle-cell
integral over `U_1^{(n)}` disintegrates along `klingenWeylMidUnipotentEmbed`, it vanishes
identically. -/
theorem klingenWeylMid_cell_integral_eq_zero_of_cuspidal {σ : K →+* K} {hσ : Function.Involutive σ}
    {n : ℕ} (hn : 2 ≤ n)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - 1), MeasurableSpace (unipotentRadical σ hd)}
    {mU1 : MeasurableSpace (unipotentRadical σ (by omega : 1 ≤ n))}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - 1), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin 1) K →* ℂˣ} {absNorm : K → ℝ} {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ (by omega : 1 ≤ n) μU χ absNorm f)
    {X : Type*} {mX : MeasurableSpace X}
    (μ' : @Measure (unipotentRadical σ (by omega : 1 ≤ n)) mU1)
    (ν : @Measure X mX) (sec : X → unipotentRadical σ (by omega : 1 ≤ n)) (s : ℂ)
    (g : splitUnitaryGroup σ n)
    (hdisint : ∫ u', f s (klingenWeylMid σ hn * u'.1.1 * g) ∂μ' =
      ∫ x, (∫ u₀, f s (klingenWeylMid σ hn *
          ((klingenWeylMidUnipotentEmbed σ hσ hn u₀).1.1 * (sec x).1.1) * g)
        ∂(μU 1 (by omega : 1 ≤ n - 1))) ∂ν) :
    ∫ u', f s (klingenWeylMid σ hn * u'.1.1 * g) ∂μ' = 0 := by
  rw [hdisint]
  have hzero : ∀ x : X, ∫ u₀, f s (klingenWeylMid σ hn *
        ((klingenWeylMidUnipotentEmbed σ hσ hn u₀).1.1 * (sec x).1.1) * g)
      ∂(μU 1 (by omega : 1 ≤ n - 1)) = 0 := fun x ↦
    innerFiber_integral_eq_zero_of_cuspidal (le_refl 1) (by omega : 1 ≤ n - 1) hf
      (klingenWeylMid σ hn) (klingenWeylMidUnipotentEmbed σ hσ hn)
      (klingenWeylMid_mul_unipotentEmbed σ hσ hn) s (sec x) g
  simp_rw [hzero]; exact integral_zero X ℂ

/-- Bruhat-grouped Klingen Eisenstein series summing over finite `Q_{r'}`-orbit representative sets
`cellReps` across all admissible double cosets `(k, t)` in `Q_{r'} \ U(n, n) / Q_r`. -/
def klingenEisensteinBruhat (σ : K →+* K) {n r' r : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (cellReps : ∀ p : ℕ × ℕ, IsAdmissibleDoubleCoset n r' r p.1 p.2 →
      Finset (splitUnitaryGroup σ n))
    (f : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) : ℂ :=
  ∑ p ∈ (admissibleCells n r' r).attach,
    ∑ γ ∈ cellReps p.1 (mem_admissibleCells_iff.mp p.2),
      f ((bruhatRep σ hr' hr (mem_admissibleCells_iff.mp p.2))⁻¹ * γ * g)

theorem klingenEisensteinBruhat_def (σ : K →+* K) {n r' r : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (cellReps : ∀ p : ℕ × ℕ, IsAdmissibleDoubleCoset n r' r p.1 p.2 →
      Finset (splitUnitaryGroup σ n))
    (f : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) :
    klingenEisensteinBruhat σ hr' hr cellReps f g =
      ∑ p ∈ (admissibleCells n r' r).attach,
        ∑ γ ∈ cellReps p.1 (mem_admissibleCells_iff.mp p.2),
          f ((bruhatRep σ hr' hr (mem_admissibleCells_iff.mp p.2))⁻¹ * γ * g) := by rfl

@[simp] theorem klingenEisensteinBruhat_zero (σ : K →+* K) {n r' r : ℕ} (hr' : r' ≤ n) (hr : r ≤ n)
    (cellReps : ∀ p : ℕ × ℕ, IsAdmissibleDoubleCoset n r' r p.1 p.2 →
      Finset (splitUnitaryGroup σ n)) (g : splitUnitaryGroup σ n) :
    klingenEisensteinBruhat σ hr' hr cellReps (0 : splitUnitaryGroup σ n → ℂ) g = 0 := by
  simp [klingenEisensteinBruhat_def]

/-- Vanishing of all constant terms `E_{Q_r, Q_{r'}}` for `r < r'`: every admissible Bruhat cell
`(k, t)` in `Q_{r'} \ U(n, n) / Q_r` has strictly positive induced corank `1 ≤ r' - k - t`, so
when each Bruhat-cell contribution unfolds to a disintegrated `U_{r'}`-integral, the entire
constant term vanishes identically. -/
theorem klingenConstantTerm_eq_zero_of_lt {σ : K →+* K} {hσ : Function.Involutive σ}
    {n r' r : ℕ} {hr' : r' ≤ n} {hr : r ≤ n} (hlt : r < r')
    {mU : ∀ (d : ℕ) (hd : d ≤ n - r), MeasurableSpace (unipotentRadical σ hd)}
    {mU' : MeasurableSpace (unipotentRadical σ hr')}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - r), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin r) K →* ℂˣ} {absNorm : K → ℝ} {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ hr μU χ absNorm f)
    (μD : @Measure (unipotentRadical σ hr') mU')
    (cellReps : ∀ p : ℕ × ℕ, IsAdmissibleDoubleCoset n r' r p.1 p.2 →
      Finset (splitUnitaryGroup σ n)) (s : ℂ) (g : splitUnitaryGroup σ n)
    (hint : ∀ (p : ℕ × ℕ) (hp : IsAdmissibleDoubleCoset n r' r p.1 p.2) γ, γ ∈ cellReps p hp →
      Integrable (fun u' : unipotentRadical σ hr' ↦
        f s ((bruhatRep σ hr' hr hp)⁻¹ * γ * (u'.1.1 * g))) μD)
    (hunfold : ∀ (p : ℕ × ℕ) (hp : IsAdmissibleDoubleCoset n r' r p.1 p.2),
      ∃ (X : Type v) (mX : MeasurableSpace X) (μ_cell : @Measure (unipotentRadical σ hr') mU')
        (ν : @Measure X mX) (sec : X → unipotentRadical σ hr'),
        (∑ γ ∈ cellReps p hp,
          ∫ u', f s ((bruhatRep σ hr' hr hp)⁻¹ * γ * (u'.1.1 * g)) ∂μD =
          ∫ u', f s ((bruhatRep σ hr' hr hp)⁻¹ * u'.1.1 * g) ∂μ_cell) ∧
        (∫ u', f s ((bruhatRep σ hr' hr hp)⁻¹ * u'.1.1 * g) ∂μ_cell =
          ∫ x, (∫ u₀, f s ((bruhatRep σ hr' hr hp)⁻¹ *
              ((bruhatUnipotentEmbed σ hσ hr' hr hp u₀).1.1 * (sec x).1.1) * g)
            ∂(μU (inducedParabolicRank r' p.1 p.2) (inducedParabolicRank_le hp))) ∂ν)) :
    klingenConstantTerm μD (klingenEisensteinBruhat σ hr' hr cellReps (f s)) g = 0 := by
  have hdef : klingenEisensteinBruhat σ hr' hr cellReps (f s) = fun x ↦
      ∑ p ∈ (admissibleCells n r' r).attach,
        ∑ γ ∈ cellReps p.1 (mem_admissibleCells_iff.mp p.2),
          f s ((bruhatRep σ hr' hr (mem_admissibleCells_iff.mp p.2))⁻¹ * γ * x) :=
    funext fun x ↦ klingenEisensteinBruhat_def σ hr' hr cellReps (f s) x
  have hcell_int : ∀ p ∈ (admissibleCells n r' r).attach,
      Integrable (fun u' : unipotentRadical σ hr' ↦
        ∑ γ ∈ cellReps p.1 (mem_admissibleCells_iff.mp p.2),
          f s ((bruhatRep σ hr' hr (mem_admissibleCells_iff.mp p.2))⁻¹ * γ * (u'.1.1 * g))) μD :=
    fun p _ ↦ integrable_sum _ fun γ hγ ↦ hint p.1 (mem_admissibleCells_iff.mp p.2) γ hγ
  rw [hdef, klingenConstantTerm_finset_sum μD _ _ g hcell_int]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  have hp : IsAdmissibleDoubleCoset n r' r p.1.1 p.1.2 := mem_admissibleCells_iff.mp p.2
  rw [klingenConstantTerm_finset_sum μD _ _ g fun γ hγ ↦ hint p.1 hp γ hγ]
  rcases hunfold p.1 hp with ⟨X, mX, μ_cell, ν, sec, hfold, hdisint⟩
  simp only [klingenConstantTerm_def]; rw [hfold]
  exact bruhatCell_integral_eq_zero_of_cuspidal hp (inducedParabolicRank_pos_of_lt hp hlt)
    hf μ_cell ν sec s g hdisint

/-- Explicit rank-1 Klingen Eisenstein series grouped into its three Bruhat cells `1`, `w_1`,
and `w_mid` (`2 ≤ n`). -/
def klingenEisensteinRankOne (σ : K →+* K) {n : ℕ} (hn : 2 ≤ n)
    (Γ₁ Γmid : Finset (splitUnitaryGroup σ n))
    (f : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) : ℂ :=
  f g + ∑ γ ∈ Γ₁, f (klingenWeylOne σ (by omega) * γ * g) +
    ∑ γ ∈ Γmid, f (klingenWeylMid σ hn * γ * g)

theorem klingenEisensteinRankOne_def (σ : K →+* K) {n : ℕ} (hn : 2 ≤ n)
    (Γ₁ Γmid : Finset (splitUnitaryGroup σ n))
    (f : splitUnitaryGroup σ n → ℂ) (g : splitUnitaryGroup σ n) :
    klingenEisensteinRankOne σ hn Γ₁ Γmid f g =
      f g + ∑ γ ∈ Γ₁, f (klingenWeylOne σ (by omega) * γ * g) +
        ∑ γ ∈ Γmid, f (klingenWeylMid σ hn * γ * g) := by rfl

@[simp] theorem klingenEisensteinRankOne_zero (σ : K →+* K) {n : ℕ} (hn : 2 ≤ n)
    (Γ₁ Γmid : Finset (splitUnitaryGroup σ n)) (g : splitUnitaryGroup σ n) :
    klingenEisensteinRankOne σ hn Γ₁ Γmid (0 : splitUnitaryGroup σ n → ℂ) g = 0 := by
  simp [klingenEisensteinRankOne_def]

/-- Exact rank-1 Klingen 3-cell constant-term reduction (`r' = r = 1`, `2 ≤ n`): on a volume-1
fundamental domain `(U_1, μD)`, the identity cell evaluates to `f_s(g)`, the middle cell `(0, 0)`
vanishes identically by cuspidality on `U(n - 1, n - 1)`, and the Weyl cell `(0, 1)` unfolds to
`(M_{w_1}(s) f_s)(g)`, giving `E_{Q_1, Q_1}(g, s; f_s) = f_s(g) + (M_{w_1}(s) f_s)(g)`. -/
theorem klingenConstantTerm_rankOne_eq_add_intertwining {σ : K →+* K} {hσ : Function.Involutive σ}
    {n : ℕ} (hn : 2 ≤ n)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - 1), MeasurableSpace (unipotentRadical σ hd)}
    {mU1 : MeasurableSpace (unipotentRadical σ (by omega : 1 ≤ n))}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - 1), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin 1) K →* ℂˣ} {absNorm : K → ℝ} {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ (by omega : 1 ≤ n) μU χ absNorm f)
    (μD μU1 μMid : @Measure (unipotentRadical σ (by omega : 1 ≤ n)) mU1) [IsProbabilityMeasure μD]
    {X : Type*} {mX : MeasurableSpace X} (ν : @Measure X mX)
    (sec : X → unipotentRadical σ (by omega : 1 ≤ n))
    (Γ₁ Γmid : Finset (splitUnitaryGroup σ n)) (s : ℂ) (g : splitUnitaryGroup σ n)
    (hint₁ : ∀ γ ∈ Γ₁, Integrable (fun u' : unipotentRadical σ (by omega : 1 ≤ n) ↦
        f s (klingenWeylOne σ (by omega) * γ * (u'.1.1 * g))) μD)
    (hintMid : ∀ γ ∈ Γmid, Integrable (fun u' : unipotentRadical σ (by omega : 1 ≤ n) ↦
        f s (klingenWeylMid σ hn * γ * (u'.1.1 * g))) μD)
    (hunfold₁ : ∑ γ ∈ Γ₁, ∫ u', f s (klingenWeylOne σ (by omega) * γ * (u'.1.1 * g)) ∂μD =
      ∫ u', f s (klingenWeylOne σ (by omega) * u'.1.1 * g) ∂μU1)
    (hunfoldMid : ∑ γ ∈ Γmid, ∫ u', f s (klingenWeylMid σ hn * γ * (u'.1.1 * g)) ∂μD =
      ∫ u', f s (klingenWeylMid σ hn * u'.1.1 * g) ∂μMid)
    (hdisintMid : ∫ u', f s (klingenWeylMid σ hn * u'.1.1 * g) ∂μMid =
      ∫ x, (∫ u₀, f s (klingenWeylMid σ hn *
          ((klingenWeylMidUnipotentEmbed σ hσ hn u₀).1.1 * (sec x).1.1) * g)
        ∂(μU 1 (by omega : 1 ≤ n - 1))) ∂ν) :
    klingenConstantTerm μD (klingenEisensteinRankOne σ hn Γ₁ Γmid (f s)) g =
      f s g + klingenIntertwiningOp μU1 (klingenWeylOne σ (by omega)) (f s) g := by
  have hdef : klingenEisensteinRankOne σ hn Γ₁ Γmid (f s) = fun x ↦
      f s x + ∑ γ ∈ Γ₁, f s (klingenWeylOne σ (by omega) * γ * x) +
        ∑ γ ∈ Γmid, f s (klingenWeylMid σ hn * γ * x) :=
    funext fun x ↦ klingenEisensteinRankOne_def σ hn Γ₁ Γmid (f s) x
  have hint0 : Integrable (fun u' : unipotentRadical σ (by omega : 1 ≤ n) ↦
      f s (u'.1.1 * g)) μD := by
    rw [show (fun u' : unipotentRadical σ (by omega : 1 ≤ n) ↦ f s (u'.1.1 * g)) =
      fun _ ↦ f s g from funext fun u' ↦ hf.left_unipotent_inv s u' g]; exact integrable_const _
  rw [hdef,
    klingenConstantTerm_add μD (hint0.add (integrable_sum _ hint₁)) (integrable_sum _ hintMid),
    klingenConstantTerm_add μD hint0 (integrable_sum _ hint₁),
    klingenConstantTerm_of_left_unipotent_inv μD (fun u' ↦ hf.left_unipotent_inv s u' g),
    klingenConstantTerm_finset_sum μD _ _ g hint₁,
    klingenConstantTerm_finset_sum μD _ _ g hintMid]
  simp only [klingenConstantTerm_def]
  rw [hunfold₁, hunfoldMid,
    klingenWeylMid_cell_integral_eq_zero_of_cuspidal hn hf μMid ν sec s g hdisintMid,
    add_zero, ← klingenIntertwiningOp_def]

/-- Exact Levi equivariance of the rank-1 Klingen intertwining operator `M_{w_1}(s)`: under the
modular-character conjugation change of variables on `U_1`,
`(M_{w_1}(s) f_s)(m(a, h) · g) = χ(a^♯) · |N(det a)|^{-s + (2n-1)/2} · (M_{w_1}(s) (L_h f_s))(g)`.
-/
theorem klingenIntertwiningOp_w1_leviEmbed {σ : K →+* K} {hσ : Function.Involutive σ}
    {n : ℕ} (hn : 1 ≤ n)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - 1), MeasurableSpace (unipotentRadical σ hd)}
    {mU1 : MeasurableSpace (unipotentRadical σ hn)}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - 1), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin 1) K →* ℂˣ} {absNorm : K → ℝ}
    (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y) (h1 : absNorm 1 = 1)
    (hpos : ∀ x : Kˣ, 0 < absNorm (x : K)) (hσNorm : ∀ x, absNorm (σ x) = absNorm x)
    {f : ℂ → splitUnitaryGroup σ n → ℂ}
    (hf : IsKlingenInducedSection hσ hn μU χ absNorm f)
    (μ : @Measure (unipotentRadical σ hn) mU1) (s : ℂ) (a : GL (Fin 1) K)
    (h : splitUnitaryGroup σ (n - 1)) (g : splitUnitaryGroup σ n)
    (hjac : ∀ F : unipotentRadical σ hn → ℂ,
      ∫ u', F (unipotentConj hn (leviEmbed σ hσ hn (a, h)) u') ∂μ =
        (klingenModChar hn absNorm (leviEmbed σ hσ hn (a, h)) : ℂ) * ∫ u', F u' ∂μ) :
    let aSharp : GL (Fin 1) K :=
      ⟨antiDiagStarInv σ a, antiDiagMat K 1 * starMat σ a.val * antiDiagMat K 1,
        antiDiagStarInv_mul_star σ a, mul_eq_one_comm.mp (antiDiagStarInv_mul_star σ a)⟩
    klingenIntertwiningOp μ (klingenWeylOne σ hn) (f s) ((leviEmbed σ hσ hn (a, h)).1 * g) =
      (χ aSharp : ℂ) * klingenWeight n 1 absNorm (-s) a *
        klingenIntertwiningOp μ (klingenWeylOne σ hn)
          (fun x ↦ f s ((leviEmbed σ hσ hn (1, h)).1 * x)) g := by
  intro aSharp; set m := leviEmbed σ hσ hn (a, h); set w₁ := klingenWeylOne σ hn
  have hconj : w₁ * m.1 * w₁⁻¹ = (leviEmbed σ hσ hn (aSharp, h)).1 :=
    klingenWeylOne_conj_leviEmbed σ hσ hn a h
  let F : unipotentRadical σ hn → ℂ :=
    fun v ↦ f s ((leviEmbed σ hσ hn (aSharp, h)).1 * (w₁ * v.1.1 * g))
  have hfun : (fun u' : unipotentRadical σ hn ↦ f s (w₁ * u'.1.1 * (m.1 * g))) =
      fun u' ↦ F (unipotentConj hn m u') :=
    funext fun u' ↦ by dsimp only [F]; congr 1; rw [unipotentConj_val, ← hconj]; group
  have hfun2 : F = fun v ↦ ((χ aSharp : ℂ) * klingenWeight n 1 absNorm s aSharp) *
      f s ((leviEmbed σ hσ hn (1, h)).1 * (w₁ * v.1.1 * g)) := funext fun v ↦ by
    dsimp only [F]; simpa using hf.left_levi_unipotent s aSharp h 1 (w₁ * v.1.1 * g)
  rw [klingenIntertwiningOp_def, hfun, hjac F, hfun2, integral_const_mul,
    klingenIntertwiningOp_def μ w₁ (fun x ↦ f s ((leviEmbed σ hσ hn (1, h)).1 * x)) g]
  have hexp := modChar_mul_klingenWeight_antiDiagStarInv hσ hn hmul h1 hpos hσNorm s a h
  dsimp only at hexp
  calc (klingenModChar hn absNorm m : ℂ) * ((χ aSharp : ℂ) * klingenWeight n 1 absNorm s aSharp *
          ∫ u', f s ((leviEmbed σ hσ hn (1, h)).1 * (w₁ * u'.1.1 * g)) ∂μ)
      = (χ aSharp : ℂ) * ((klingenModChar hn absNorm m : ℂ) * klingenWeight n 1 absNorm s aSharp) *
          ∫ u', f s ((leviEmbed σ hσ hn (1, h)).1 * (w₁ * u'.1.1 * g)) ∂μ := by ring
    _ = _ := by rw [hexp]

/-- `GL_1(K)`-equivariance specialization (`h = 1`) of `klingenIntertwiningOp_w1_leviEmbed`:
`(M_{w_1}(s) f_s)(m(a, 1) · g) = χ(a^♯) · |N(det a)|^{-s + (2n-1)/2} · (M_{w_1}(s) f_s)(g)`. -/
theorem klingenIntertwiningOp_w1_leviEmbed_gl {σ : K →+* K} {hσ : Function.Involutive σ}
    {n : ℕ} (hn : 1 ≤ n)
    {mU : ∀ (d : ℕ) (hd : d ≤ n - 1), MeasurableSpace (unipotentRadical σ hd)}
    {mU1 : MeasurableSpace (unipotentRadical σ hn)}
    {μU : ∀ (d : ℕ) (hd : d ≤ n - 1), @Measure (unipotentRadical σ hd) (mU d hd)}
    {χ : GL (Fin 1) K →* ℂˣ} {absNorm : K → ℝ}
    (hmul : ∀ x y, absNorm (x * y) = absNorm x * absNorm y) (h1 : absNorm 1 = 1)
    (hpos : ∀ x : Kˣ, 0 < absNorm (x : K)) (hσNorm : ∀ x, absNorm (σ x) = absNorm x)
    {f : ℂ → splitUnitaryGroup σ n → ℂ} (hf : IsKlingenInducedSection hσ hn μU χ absNorm f)
    (μ : @Measure (unipotentRadical σ hn) mU1) (s : ℂ) (a : GL (Fin 1) K)
    (g : splitUnitaryGroup σ n)
    (hjac : ∀ F : unipotentRadical σ hn → ℂ,
      ∫ u', F (unipotentConj hn (leviEmbed σ hσ hn (a, 1)) u') ∂μ =
        (klingenModChar hn absNorm (leviEmbed σ hσ hn (a, 1)) : ℂ) * ∫ u', F u' ∂μ) :
    let aSharp : GL (Fin 1) K :=
      ⟨antiDiagStarInv σ a, antiDiagMat K 1 * starMat σ a.val * antiDiagMat K 1,
        antiDiagStarInv_mul_star σ a, mul_eq_one_comm.mp (antiDiagStarInv_mul_star σ a)⟩
    klingenIntertwiningOp μ (klingenWeylOne σ hn) (f s) ((leviEmbed σ hσ hn (a, 1)).1 * g) =
      (χ aSharp : ℂ) * klingenWeight n 1 absNorm (-s) a *
        klingenIntertwiningOp μ (klingenWeylOne σ hn) (f s) g := by
  have h11 : (leviEmbed σ hσ hn (1, 1)).1 = 1 := by
    change (leviEmbed σ hσ hn 1).1 = 1; rw [map_one]; rfl
  simpa [h11] using klingenIntertwiningOp_w1_leviEmbed hn hmul h1 hpos hσNorm hf μ s a 1 g hjac

/-- Explicit 2-cell rank-1 Eisenstein series on `U(1, 1)` (`n = 1, r = 1`), where the middle
Bruhat cell is absent. -/
def klingenEisensteinRankOneN1 (σ : K →+* K) (Γ₁ : Finset (splitUnitaryGroup σ 1))
    (f : splitUnitaryGroup σ 1 → ℂ) (g : splitUnitaryGroup σ 1) : ℂ :=
  f g + ∑ γ ∈ Γ₁, f (klingenWeylOne σ le_rfl * γ * g)

theorem klingenEisensteinRankOneN1_def (σ : K →+* K) (Γ₁ : Finset (splitUnitaryGroup σ 1))
    (f : splitUnitaryGroup σ 1 → ℂ) (g : splitUnitaryGroup σ 1) :
    klingenEisensteinRankOneN1 σ Γ₁ f g = f g + ∑ γ ∈ Γ₁, f (klingenWeylOne σ le_rfl * γ * g) := by
  rfl

@[simp] theorem klingenEisensteinRankOneN1_zero (σ : K →+* K) (Γ₁ : Finset (splitUnitaryGroup σ 1))
    (g : splitUnitaryGroup σ 1) :
    klingenEisensteinRankOneN1 σ Γ₁ (0 : splitUnitaryGroup σ 1 → ℂ) g = 0 := by
  simp [klingenEisensteinRankOneN1_def]

/-- Degenerate rank-1 constant term for `n = 1, r = 1`: with only two Bruhat cells `(1, 0)` and
`(0, 1)` and no cuspidality condition on `U(0, 0)`,
`E_{Q_1, Q_1}(g; f) = f(g) + (M_{w_1} f)(g)`. -/
theorem klingenConstantTerm_rankOne_n1 {σ : K →+* K}
    {mU1 : MeasurableSpace (unipotentRadical σ (le_refl 1))}
    (μD μU1 : @Measure (unipotentRadical σ (le_refl 1)) mU1) [IsProbabilityMeasure μD]
    (Γ₁ : Finset (splitUnitaryGroup σ 1)) (f : splitUnitaryGroup σ 1 → ℂ)
    (g : splitUnitaryGroup σ 1)
    (hinv : ∀ u' : unipotentRadical σ (le_refl 1), f (u'.1.1 * g) = f g)
    (hint₁ : ∀ γ ∈ Γ₁, Integrable (fun u' : unipotentRadical σ (le_refl 1) ↦
        f (klingenWeylOne σ le_rfl * γ * (u'.1.1 * g))) μD)
    (hunfold₁ : ∑ γ ∈ Γ₁, ∫ u', f (klingenWeylOne σ le_rfl * γ * (u'.1.1 * g)) ∂μD =
      ∫ u', f (klingenWeylOne σ le_rfl * u'.1.1 * g) ∂μU1) :
    klingenConstantTerm μD (klingenEisensteinRankOneN1 σ Γ₁ f) g =
      f g + klingenIntertwiningOp μU1 (klingenWeylOne σ le_rfl) f g := by
  have hdef : klingenEisensteinRankOneN1 σ Γ₁ f = fun x ↦
      f x + ∑ γ ∈ Γ₁, f (klingenWeylOne σ le_rfl * γ * x) :=
    funext fun x ↦ klingenEisensteinRankOneN1_def σ Γ₁ f x
  have hint0 : Integrable (fun u' : unipotentRadical σ (le_refl 1) ↦ f (u'.1.1 * g)) μD := by
    rw [show (fun u' : unipotentRadical σ (le_refl 1) ↦ f (u'.1.1 * g)) = fun _ ↦ f g from
      funext hinv]; exact integrable_const _
  rw [hdef,
    klingenConstantTerm_add μD hint0 (integrable_sum _ hint₁),
    klingenConstantTerm_of_left_unipotent_inv μD hinv,
    klingenConstantTerm_finset_sum μD _ _ g hint₁]
  simp only [klingenConstantTerm_def]; rw [hunfold₁, ← klingenIntertwiningOp_def]

end ConstantTermUnfolding

/-! ### 4. Concrete Non-Vacuity Witnesses -/
section NonVacuity

private theorem ringHom_id_involutive (R : Type*) [NonAssocSemiring R] :
    Function.Involutive (RingHom.id R) := fun _ ↦ rfl

private def zmod3UnipotentElem (z : ZMod 3) :
    unipotentRadical (RingHom.id (ZMod 3)) (le_refl 1) :=
  heisenbergElem (RingHom.id (ZMod 3)) (ringHom_id_involutive (ZMod 3)) (le_refl 1) 0
    (Matrix.of fun _ _ ↦ z) (by ext i j; fin_cases i; fin_cases j; simp)

private theorem zmod3UnipotentElem_mul (z₁ z₂ : ZMod 3) :
    zmod3UnipotentElem z₁ * zmod3UnipotentElem z₂ = zmod3UnipotentElem (z₁ + z₂) := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
  dsimp only [zmod3UnipotentElem]
  rw [heisenbergElem_mul, heisenbergElem_val, heisenbergElem_val]
  simp only [add_zero, Matrix.zero_mul]; rfl

private theorem zmod3UnipotentElem_bij : Function.Bijective zmod3UnipotentElem := by
  refine ⟨fun z₁ z₂ h ↦ ?_, fun u ↦ ?_⟩
  · have hv := congrArg (fun u : unipotentRadical (RingHom.id (ZMod 3)) (le_refl 1) ↦
      u.1.1.1.val (block3Equiv (le_refl 1) (.inl 0)) (block3Equiv (le_refl 1) (.inr (.inr 0)))) h
    dsimp only [zmod3UnipotentElem] at hv
    rw [heisenbergElem_val, heisenbergElem_val, heisenbergMat_def, heisenbergMat_def,
      block3Mat_apply_inl_inr, block3Mat_apply_inl_inr] at hv
    simpa [Matrix.mul_apply, antiDiagMat_apply, Fin.rev_zero] using hv
  · rcases (exists_unique_heisenbergElem (RingHom.id (ZMod 3)) (ringHom_id_involutive (ZMod 3))
      (le_refl 1) u).exists with ⟨⟨b, z⟩, hz, rfl⟩
    refine ⟨z 0 0, ?_⟩
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
    dsimp only [zmod3UnipotentElem]; rw [heisenbergElem_val, heisenbergElem_val]
    congr 1; · ext i j; fin_cases j
    · ext i j; fin_cases i; fin_cases j; rfl

private theorem zmod3UnipotentElem_zero : zmod3UnipotentElem 0 = 1 := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
  dsimp only [zmod3UnipotentElem]; rw [heisenbergElem_val]
  rw [show (Matrix.of fun _ _ ↦ (0 : ZMod 3) : Matrix (Fin 1) (Fin 1) (ZMod 3)) = 0 by ext i j; rfl]
  exact heisenbergMat_zero (RingHom.id (ZMod 3)) (le_refl 1)

private def zmod3CuspChar : ZMod 3 → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => 0

private theorem zmod3CuspChar_sum (z₀ : ZMod 3) : ∑ z : ZMod 3, zmod3CuspChar (z + z₀) = 0 := by
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  fin_cases z₀
  · change (1 : ℂ) + (-1 + 0) = 0; norm_num
  · change (-1 : ℂ) + (0 + 1) = 0; norm_num
  · change (0 : ℂ) + (1 + -1) = 0; norm_num

/-- Genuine nonzero cuspidal function on `U(1, 1)` over `ZMod 3` (characteristic `3 ≠ 2`) with
respect to the exact Haar (counting) measure on `U_1`, and its induced nonzero Klingen section on
`U(2, 2)` (`n = 2, r = 1`). -/
private theorem zmod3_cuspidal_and_klingenSection_nonvacuous :
    let σ := RingHom.id (ZMod 3)
    let _ : ∀ (d : ℕ) (hd : d ≤ 1), MeasurableSpace (unipotentRadical σ hd) := fun _ _ ↦ ⊤
    (∃ φ : splitUnitaryGroup σ 1 → ℂ,
      IsCuspidalUnitary (fun _ _ ↦ Measure.count) φ ∧ φ 1 = 1) ∧
    (∃ f : ℂ → splitUnitaryGroup σ 2 → ℂ,
      IsKlingenInducedSection (σ := σ) (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2)
        (fun _ _ ↦ Measure.count) 1 (fun _ ↦ 1) f ∧ f 0 1 = 1) := by
  classical
  let σ := RingHom.id (ZMod 3)
  let _ : ∀ (d : ℕ) (hd : d ≤ 1), MeasurableSpace (unipotentRadical σ hd) := fun _ _ ↦ ⊤
  let e : ZMod 3 ≃ unipotentRadical σ (le_refl 1) :=
    Equiv.ofBijective zmod3UnipotentElem zmod3UnipotentElem_bij
  let φ : splitUnitaryGroup σ 1 → ℂ := fun g ↦
    if h : ∃ z : ZMod 3, (zmod3UnipotentElem z).1.1 = g then zmod3CuspChar (Classical.choose h)
    else 0
  have hφ_elem : ∀ z : ZMod 3, φ (zmod3UnipotentElem z).1.1 = zmod3CuspChar z := fun z ↦ by
    have hex : ∃ z' : ZMod 3, (zmod3UnipotentElem z').1.1 = (zmod3UnipotentElem z).1.1 := ⟨z, rfl⟩
    dsimp only [φ]; split_ifs
    rw [zmod3UnipotentElem_bij.1 (Subtype.ext (Subtype.ext (Classical.choose_spec hex)))]
  have hφ1 : φ 1 = 1 := by
    have h1 : (1 : splitUnitaryGroup σ 1) = (zmod3UnipotentElem 0).1.1 := by
      rw [zmod3UnipotentElem_zero]; rfl
    rw [h1, hφ_elem 0]; rfl
  have hφ_cusp : IsCuspidalUnitary (fun _ _ ↦ Measure.count) φ := by
    intro d hd1 hdm h
    have hd_eq : d = 1 := by omega
    subst hd_eq
    have : Fintype (unipotentRadical σ (le_refl 1)) := Fintype.ofEquiv (ZMod 3) e
    have : MeasurableSingletonClass (unipotentRadical σ (le_refl 1)) := ⟨fun _ ↦ trivial⟩
    rw [integral_fintype Integrable.of_finite]
    simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
    by_cases hh : ∃ z₀ : ZMod 3, (zmod3UnipotentElem z₀).1.1 = h
    · rcases hh with ⟨z₀, rfl⟩; rw [← Equiv.sum_comp e]
      have hterm : ∀ z : ZMod 3,
          φ ((e z).1.1 * (zmod3UnipotentElem z₀).1.1) = zmod3CuspChar (z + z₀) := fun z ↦ by
        change φ ((zmod3UnipotentElem z * zmod3UnipotentElem z₀).1.1) = _
        rw [zmod3UnipotentElem_mul, hφ_elem]
      simp_rw [hterm]; exact zmod3CuspChar_sum z₀
    · refine Finset.sum_eq_zero fun u₀ _ ↦ ?_
      have hnot : ¬ ∃ z : ZMod 3, (zmod3UnipotentElem z).1.1 = u₀.1.1 * h := by
        rintro ⟨z, hz⟩; rcases zmod3UnipotentElem_bij.2 u₀ with ⟨z₁, rfl⟩; apply hh
        refine ⟨z - z₁, ?_⟩
        have hmul := congrArg (fun x ↦ ((zmod3UnipotentElem (-z₁)).1.1) * x) hz
        rw [← mul_assoc] at hmul
        change (zmod3UnipotentElem (-z₁) * zmod3UnipotentElem z).1.1 =
          (zmod3UnipotentElem (-z₁) * zmod3UnipotentElem z₁).1.1 * h at hmul
        rw [zmod3UnipotentElem_mul, zmod3UnipotentElem_mul, neg_add_cancel,
          zmod3UnipotentElem_zero, show (-z₁ + z : ZMod 3) = z - z₁ by ring] at hmul
        simpa using hmul
      dsimp only [φ]; rw [dite_eq_right_iff.mpr fun h' ↦ absurd h' hnot]
  let f : ℂ → splitUnitaryGroup σ 2 → ℂ := fun _ g ↦
    if hg : g ∈ klingenParabolic σ 2 1 (by omega) then
      φ (leviProj σ (by omega : 1 ≤ 2) ⟨g, hg⟩).2
    else 0
  have hf1 : f 0 1 = 1 := by
    have h1 : (1 : splitUnitaryGroup σ 2) ∈ klingenParabolic σ 2 1 (by omega) :=
      (klingenParabolic σ 2 1 (by omega)).one_mem
    dsimp only [f]; split_ifs
    change φ (leviProj σ (by omega : 1 ≤ 2) 1).2 = 1; rw [map_one]; exact hφ1
  have hf_sec : IsKlingenInducedSection (σ := σ) (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2)
      (fun _ _ ↦ Measure.count) 1 (fun _ ↦ 1) f := by
    refine ⟨?_, ?_, ?_⟩
    · intro s u g
      by_cases hg : g ∈ klingenParabolic σ 2 1 (by omega)
      · have hug : u.1.1 * g ∈ klingenParabolic σ 2 1 (by omega) :=
          (klingenParabolic σ 2 1 (by omega)).mul_mem u.1.2 hg
        dsimp only [f]; split_ifs
        have hu : leviProj σ (by omega : 1 ≤ 2) u.1 = 1 :=
          MonoidHom.mem_ker.mp ((unipotentRadical_def σ (by omega : 1 ≤ 2)) ▸ u.2)
        have hproj : leviProj σ (by omega : 1 ≤ 2) ⟨u.1.1 * g, hug⟩ =
            leviProj σ (by omega : 1 ≤ 2) ⟨g, hg⟩ := by
          change leviProj σ _ (u.1 * ⟨g, hg⟩) = _
          rw [map_mul, hu, one_mul]
        rw [hproj]
      · have hug : u.1.1 * g ∉ klingenParabolic σ 2 1 (by omega) := fun h ↦ hg <| by
          have := (klingenParabolic σ 2 1 (by omega)).mul_mem
            ((klingenParabolic σ 2 1 (by omega)).inv_mem u.1.2) h; simpa [mul_assoc] using this
        dsimp only [f]; split_ifs; rfl
    · intro s a g
      have hkw : klingenWeight 2 1 (fun _ : ZMod 3 ↦ (1 : ℝ)) s a = 1 := by
        rw [klingenWeight_def]; simp
      have h1a : ((1 : GL (Fin 1) (ZMod 3) →* ℂˣ) a : ℂ) = 1 := rfl
      rw [h1a, hkw, one_mul, one_mul]
      by_cases hg : g ∈ klingenParabolic σ 2 1 (by omega)
      · have hmg : (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (a, 1)).1 * g ∈
            klingenParabolic σ 2 1 (by omega) :=
          (klingenParabolic σ 2 1 (by omega)).mul_mem
            (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (a, 1)).2 hg
        dsimp only [f]; split_ifs
        have hproj : (leviProj σ (by omega : 1 ≤ 2) ⟨_, hmg⟩).2 =
            (leviProj σ (by omega : 1 ≤ 2) ⟨g, hg⟩).2 := by
          change (leviProj σ _
            (leviEmbed σ (ringHom_id_involutive (ZMod 3)) _ (a, 1) * ⟨g, hg⟩)).2 = _
          rw [map_mul, leviProj_comp_leviEmbed]; simp
        rw [hproj]
      · have hmg : (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (a, 1)).1 * g ∉
            klingenParabolic σ 2 1 (by omega) := fun h ↦ hg <| by
          have := (klingenParabolic σ 2 1 (by omega)).mul_mem
            ((klingenParabolic σ 2 1 (by omega)).inv_mem
              (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (a, 1)).2) h
          simpa [mul_assoc] using this
        dsimp only [f]; split_ifs; rfl
    · intro s g
      by_cases hg : g ∈ klingenParabolic σ 2 1 (by omega)
      · have hfun : (fun h : splitUnitaryGroup σ (2 - 1) ↦
            f s ((leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).1 * g)) =
            fun h ↦ φ (h * (leviProj σ (by omega : 1 ≤ 2) ⟨g, hg⟩).2) := by
          ext h
          have hmg : (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).1 *
              g ∈ klingenParabolic σ 2 1 (by omega) :=
            (klingenParabolic σ 2 1 (by omega)).mul_mem
              (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).2 hg
          dsimp only [f]; split_ifs
          change φ (leviProj σ _
            (leviEmbed σ (ringHom_id_involutive (ZMod 3)) _ (1, h) * ⟨g, hg⟩)).2 = _
          rw [map_mul, leviProj_comp_leviEmbed]; rfl
        rw [hfun]; exact isCuspidalUnitary_right_translate (fun _ _ ↦ Measure.count) hφ_cusp _
      · have hfun : (fun h : splitUnitaryGroup σ (2 - 1) ↦
            f s ((leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).1 * g)) =
            0 := by
          ext h
          have hmg : (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).1 *
              g ∉ klingenParabolic σ 2 1 (by omega) := fun hh ↦ hg <| by
            have := (klingenParabolic σ 2 1 (by omega)).mul_mem
              ((klingenParabolic σ 2 1 (by omega)).inv_mem
                (leviEmbed σ (ringHom_id_involutive (ZMod 3)) (by omega : 1 ≤ 2) (1, h)).2) hh
            simpa [mul_assoc] using this
          dsimp only [f, Pi.zero_apply]; split_ifs; rfl
        rw [hfun]; exact isCuspidalUnitary_zero (fun _ _ ↦ Measure.count)
  exact ⟨⟨φ, hφ_cusp, hφ1⟩, ⟨f, hf_sec, hf1⟩⟩

/-- Nontriviality over `ℂ` with complex conjugation: `klingenWeylMidUnipotentEmbed` maps a
nontrivial element of `U_1^{(1)}` to a nontrivial element of `U_1^{(2)}`, and `klingenWeight`
takes nontrivial complex powers on `GL_1(ℂ)`. -/
private theorem complex_klingenInduction_nonvacuous :
    let σ := starRingEnd ℂ
    (∃ u₀ : unipotentRadical σ (show 1 ≤ 2 - 1 by omega),
      u₀ ≠ 1 ∧ klingenWeylMidUnipotentEmbed σ star_involutive (le_refl 2) u₀ ≠ 1) ∧
    (∃ a : GL (Fin 1) ℂ,
      klingenWeight 2 1 (fun z : ℂ ↦ ‖z‖ ^ 2) 1 a = (4 : ℂ) ^ ((5 : ℂ) / 2)) := by
  let σ := starRingEnd ℂ
  have hu₀ : ∃ u₀ : unipotentRadical σ (show 1 ≤ 2 - 1 by omega),
      u₀ ≠ 1 ∧ klingenWeylMidUnipotentEmbed σ star_involutive (le_refl 2) u₀ ≠ 1 := by
    let u₀ : unipotentRadical σ (show 1 ≤ 2 - 1 by omega) :=
      heisenbergElem σ star_involutive (show 1 ≤ 2 - 1 by omega) 0 (Matrix.of fun _ _ ↦ (1 : ℂ))
        (by ext i j; fin_cases i; fin_cases j; simp)
    have hne : u₀ ≠ 1 := by
      intro h
      have hv := congrArg (fun u : unipotentRadical σ (show 1 ≤ 2 - 1 by omega) ↦
        u.1.1.1.val (block3Equiv (show 1 ≤ 2 - 1 by omega) (.inl 0))
          (block3Equiv (show 1 ≤ 2 - 1 by omega) (.inr (.inr 0)))) h
      dsimp only [u₀] at hv
      rw [heisenbergElem_val, heisenbergMat_def, block3Mat_apply_inl_inr] at hv
      have h1 : (1 : unipotentRadical σ (show 1 ≤ 2 - 1 by omega)).1.1.1.val
          (block3Equiv (show 1 ≤ 2 - 1 by omega) (.inl 0))
          (block3Equiv (show 1 ≤ 2 - 1 by omega) (.inr (.inr 0))) = 0 := by
        change (1 : Matrix (Fin 2) (Fin 2) ℂ) _ _ = 0; simp
      rw [h1] at hv
      simp [Matrix.mul_apply, antiDiagMat_apply, Fin.rev_zero] at hv
    refine ⟨u₀, hne, fun h ↦ hne ?_⟩
    exact klingenWeylMidUnipotentEmbed_injective σ star_involutive (le_refl 2)
      (h.trans (map_one _).symm)
  have ha : ∃ a : GL (Fin 1) ℂ,
      klingenWeight 2 1 (fun z : ℂ ↦ ‖z‖ ^ 2) 1 a = (4 : ℂ) ^ ((5 : ℂ) / 2) := by
    let a : GL (Fin 1) ℂ :=
      ⟨Matrix.of fun _ _ ↦ (2 : ℂ), Matrix.of fun _ _ ↦ (2⁻¹ : ℂ),
        by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply],
        by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩
    refine ⟨a, ?_⟩
    rw [klingenWeight_def]
    have hdet : (a.det : ℂ) = 2 := by
      change (Matrix.of fun _ _ : Fin 1 ↦ (2 : ℂ)).det = 2; simp
    rw [hdet]; norm_num
  exact ⟨hu₀, ha⟩

end NonVacuity
end PaperLib.NumberTheory.Automorphic.UnitaryKlingen
end
