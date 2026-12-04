module

public import PaperLib.Algebra.ClusterScattering.AdmissibleCut
public import PaperLib.Algebra.ClusterScattering.CompanionMutation

/-!
# Seven's Path and Cycle Contraction Theory and Non-Skew-Symmetric Rank-4 Obstruction

This module establishes Seven's chordless path and cycle contraction theorems for signed companion
mutation families, transfers them to real-root tropical `Y`-seed patterns, and constructs Seven's
non-skew-symmetric rank-$4$ obstruction matrix:

1. **Chordless directed path contraction**: every chordless directed path `p` in $\Gamma(B)$ for
   `(B, A)` in a signed companion mutation family has `companionPathPosCount A p ≤ 1`.
2. **Chordless cycle contraction and admissibility**: strong induction on cycle length shows every
   oriented chordless cycle has `companionCyclePosCount A c = 1` and every non-oriented chordless
   cycle has `Even (companionCyclePosCount A c)`, yielding companion and cut admissibility.
3. **Transfer to real-root `Y`-seed patterns**: specializes the path, cycle, admissibility,
   admissible-cut, and Barot–Geiss–Zelevinsky / Seven sign-flip uniqueness theorems to
   `HasRealRootYSeedPattern B₀ d` at every mutation word `w`.
4. **Seven's non-skew-symmetric rank-$4$ obstruction**: defines `sevenNonSkewSymmMatrix` with
   weight $d = (1, 1, 2, 1)$, proves it admits no admissible companion or cut, and deduces
   unconditionally that it fails `HasRealRootYSeedPattern` for every `d : Fin 4 → ℤ`.

## Main declarations

- `TauCeti.IsSignedCompanionMutationFamily.companionPathPosCount_le_one`,
  `TauCeti.IsSignedCompanionMutationFamily.companionCyclePosCount_eq_one`,
  `TauCeti.IsSignedCompanionMutationFamily.even_companionCyclePosCount`,
  `TauCeti.IsSignedCompanionMutationFamily.isAdmissibleQuasiCartanCompanion`,
  `TauCeti.IsSignedCompanionMutationFamily.isAdmissibleCut_companionPosCut`
- `TauCeti.HasRealRootYSeedPattern.companionPathPosCount_le_one`,
  `TauCeti.HasRealRootYSeedPattern.companionCyclePosCount_eq_one`,
  `TauCeti.HasRealRootYSeedPattern.even_companionCyclePosCount`,
  `TauCeti.HasRealRootYSeedPattern.isAdmissibleQuasiCartanCompanion`,
  `TauCeti.HasRealRootYSeedPattern.isAdmissibleCut_companionPosCut`,
  `TauCeti.HasRealRootYSeedPattern.exists_companionTupleSignFlip_eq`,
  `TauCeti.HasRealRootYSeedPattern.exists_companionSignFlipSeq_eq`
- `TauCeti.sevenNonSkewSymmMatrix`, `TauCeti.isSkewSymmetrizer_sevenNonSkewSymmMatrix`,
  `TauCeti.not_isSkewSymmetrizer_one_sevenNonSkewSymmMatrix`,
  `TauCeti.not_isAcyclicDiagram_sevenNonSkewSymmMatrix`,
  `TauCeti.not_isAdmissibleQuasiCartanCompanion_sevenNonSkewSymmMatrix`,
  `TauCeti.not_isAdmissibleCut_sevenNonSkewSymmMatrix`,
  `TauCeti.not_hasRealRootYSeedPattern_sevenNonSkewSymmMatrix`,
  `TauCeti.exists_nonSkewSymmetric_isSkewSymmetrizer_not_hasRealRootYSeedPattern`
-/

@[expose] public section

open Matrix PaperLib.Algebra.ClusterScattering

namespace TauCeti

/-! ### 1. Local Mutation Helpers and Chordless Directed Path Contraction -/

section LocalHelpers

variable {I : Type*} {d : I → ℤ} {P : Matrix I I ℤ → Matrix I I ℤ → Prop}

private theorem isQuasiCartanCompanion_apply_ne_zero {B A : Matrix I I ℤ}
    (hQ : IsQuasiCartanCompanion B A d) {i j : I} (hij : i ≠ j) (hB : B i j ≠ 0) : A i j ≠ 0 :=
  abs_ne_zero.mp (by rw [hQ.abs_offDiag i j hij]; exact abs_ne_zero.mpr hB)

private theorem isQuasiCartanCompanion_apply_eq_zero {B A : Matrix I I ℤ}
    (hQ : IsQuasiCartanCompanion B A d) {i j : I} (hij : i ≠ j) (hB : B i j = 0) : A i j = 0 :=
  abs_eq_zero.mp (by rw [hQ.abs_offDiag i j hij, hB, abs_zero])

variable [DecidableEq I]

private theorem squareMatrixMutation_apply_eq_of_zero {B : Matrix I I ℤ} {k i j : I}
    (hi : i ≠ k) (hj : j ≠ k) (h0 : B i k = 0 ∨ B k j = 0) :
    squareMatrixMutation B k i j = B i j := by
  rw [squareMatrixMutation_apply_of_ne hi hj]; rcases h0 with h | h <;> simp [h]

private theorem companionMutation_apply_eq_of_zero {B A : Matrix I I ℤ} {k i j : I} {η : ℤ}
    (hij : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) (h0 : B i k = 0 ∨ B k j = 0) :
    companionMutation B A k η i j = A i j := by
  rw [companionMutation_apply_of_ne hij hi hj]; rcases h0 with h | h <;> simp [h]

private theorem squareMatrixMutation_contract_of_mul_pos {B : Matrix I I ℤ} {x k y : I}
    (hxk : x ≠ k) (hky : k ≠ y) (hBxy : B x y = 0) (hm : 0 < B x k * B k y) :
    (0 < squareMatrixMutation B k x y ↔ 0 < B x k) ∧
      (squareMatrixMutation B k x y < 0 ↔ B x k < 0) ∧
      squareMatrixMutation B k x y ≠ 0 := by
  rw [squareMatrixMutation_apply_of_ne hxk hky.symm, hBxy, zero_add]
  rcases mul_pos_iff.mp hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [posPart_eq_self.mpr h1.le, posPart_eq_self.mpr h2.le, negPart_eq_zero.mpr h1.le,
      negPart_eq_zero.mpr h2.le, mul_zero, sub_zero]
    have hp : 0 < B x k * B k y := mul_pos h1 h2
    exact ⟨by omega, by omega, hp.ne'⟩
  · rw [posPart_eq_zero.mpr h1.le, posPart_eq_zero.mpr h2.le, negPart_eq_neg.mpr h1.le,
      negPart_eq_neg.mpr h2.le, mul_zero, zero_sub, neg_mul_neg]
    have hp : 0 < B x k * B k y := mul_pos_of_neg_of_neg h1 h2
    exact ⟨by omega, by omega, by omega⟩

private theorem companionMutation_pos_indicator_contract (hP : IsSignedCompanionMutationFamily d P)
    {B A : Matrix I I ℤ} (hmem : P B A) {x k y : I} (η : ℤ)
    (hxk : x ≠ k) (hky : k ≠ y) (hxy : x ≠ y) (hBxy : B x y = 0) (hm : 0 < B x k * B k y) :
    (if 0 < companionMutation B A k η x y then (1 : ℕ) else 0) =
      (if 0 < A x k then 1 else 0) + (if 0 < A k y then 1 else 0) := by
  have hQ := hP.isQuasiCartanCompanion hmem
  have hAxk := isQuasiCartanCompanion_apply_ne_zero hQ hxk (left_ne_zero_of_mul hm.ne')
  have hAky := isQuasiCartanCompanion_apply_ne_zero hQ hky (right_ne_zero_of_mul hm.ne')
  rw [companionMutation_apply_of_ne hxy hxk hky.symm,
    isQuasiCartanCompanion_apply_eq_zero hQ hxy hBxy, zero_sub, posPart_eq_self.mpr hm.le]
  rcases lt_or_gt_of_ne hAxk with h1 | h1 <;> rcases lt_or_gt_of_ne hAky with h2 | h2
  · rw [Int.sign_eq_one_of_pos (mul_pos_of_neg_of_neg h1 h2), one_mul]
    simp only [show ¬ 0 < -(B x k * B k y) by omega, h1.not_gt, h2.not_gt, ite_false]
  · rw [Int.sign_eq_neg_one_of_neg (mul_neg_of_neg_of_pos h1 h2), neg_one_mul, neg_neg]
    simp only [hm, h1.not_gt, h2, ite_true, ite_false, zero_add]
  · rw [Int.sign_eq_neg_one_of_neg (mul_neg_of_pos_of_neg h1 h2), neg_one_mul, neg_neg]
    simp only [hm, h1, h2.not_gt, ite_true, ite_false, add_zero]
  · exact absurd ⟨h1, h2⟩ (hP.not_both_pos_of_mul_pos hmem hm)

end LocalHelpers

section PathContraction

variable {I : Type*} [DecidableEq I] {d : I → ℤ} {P : Matrix I I ℤ → Matrix I I ℤ → Prop}

private theorem path_contract_step (hP : IsSignedCompanionMutationFamily d P)
    {B A : Matrix I I ℤ} (hmem : P B A) {x k y : I} {rest : List I}
    (hp : IsChordlessDirectedPath B (x :: k :: y :: rest)) :
    ∃ B' A', P B' A' ∧ IsChordlessDirectedPath B' (x :: y :: rest) ∧
      companionPathPosCount A' (x :: y :: rest) =
        companionPathPosCount A (x :: k :: y :: rest) := by
  have hB := (hP.isQuasiCartanCompanion hmem).isSkewSymmetrizer
  obtain ⟨-, hnd, harrow, hnochord⟩ := (isChordlessDirectedPath_iff B _).mp hp
  obtain ⟨hx_not, hnd1⟩ := List.nodup_cons.mp hnd
  obtain ⟨hk_not, hnd2⟩ := List.nodup_cons.mp hnd1
  have hxk : x ≠ k := fun h ↦ hx_not (by simp [h])
  have hxy : x ≠ y := fun h ↦ hx_not (by simp [h])
  have hky : k ≠ y := fun h ↦ hk_not (by simp [h])
  have hBxk : 0 < B x k := harrow 0 (by simp)
  have hm : 0 < B x k * B k y := mul_pos hBxk (harrow 1 (by simp))
  have hB_zero : ∀ r s (hs : s < (x :: k :: y :: rest).length) (hrs : r + 2 ≤ s),
      B ((x :: k :: y :: rest)[r]'(by omega)) (x :: k :: y :: rest)[s] = 0 := fun r s hs hrs ↦ by
    by_contra hne; exact hnochord r s hs hrs (hB.hasDiagramEdge_iff.mpr hne)
  have hBxy : B x y = 0 := hB_zero 0 2 (by simp) (by omega)
  have hk_rest : ∀ u ∈ rest, u ≠ k ∧ B k u = 0 ∧ B u k = 0 := by
    intro u hu; obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hu
    have hBku : B k rest[idx] = 0 := hB_zero 1 (idx + 3) (by simp; omega) (by omega)
    exact ⟨fun h ↦ hk_not (List.mem_cons_of_mem y (h ▸ hu)), hBku, hB.apply_eq_zero_iff.mp hBku⟩
  obtain ⟨η, -, hmem'⟩ := hP.mutate_mem hmem k
  set B' := squareMatrixMutation B k; set A' := companionMutation B A k η
  have hB' := hB.squareMatrixMutation k
  refine ⟨B', A', hmem', ⟨List.cons_ne_nil _ _,
      List.nodup_cons.mpr ⟨fun h ↦ hx_not (List.mem_cons_of_mem k h), hnd2⟩, ?_, ?_⟩, ?_⟩
  · intro r hr
    rcases r with _ | r
    · exact ((squareMatrixMutation_contract_of_mul_pos hxk hky hBxy hm).1).mpr hBxk
    · have hr1 : r < (y :: rest).length := by simp at hr ⊢; omega
      have hr2 : r < rest.length := by simp at hr ⊢; omega
      have hstep : 0 < B (y :: rest)[r] rest[r] := harrow (r + 2) (by simp at hr ⊢; omega)
      have huk : (y :: rest)[r] ≠ k := fun h ↦ hk_not (h ▸ List.getElem_mem hr1)
      obtain ⟨hvk, hBkv, -⟩ := hk_rest _ (List.getElem_mem hr2)
      change 0 < B' (y :: rest)[r] rest[r]
      rw [show B' (y :: rest)[r] rest[r] = B (y :: rest)[r] rest[r] from
        squareMatrixMutation_apply_eq_of_zero huk hvk (Or.inr hBkv)]
      exact hstep
  · intro r s hs hrs
    obtain ⟨s', rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 2 ≤ s)
    have hs' : s' < rest.length := by simp at hs; omega
    obtain ⟨hvk, hBkv, -⟩ := hk_rest _ (List.getElem_mem hs')
    rw [hB'.hasDiagramEdge_iff, not_not]
    rcases r with _ | r
    · exact (squareMatrixMutation_apply_eq_of_zero hxk hvk (Or.inr hBkv)).trans
        (hB_zero 0 (s' + 3) (by simp; omega) (by omega))
    · have hr1 : r < (y :: rest).length := by simp at hs ⊢; omega
      have huk : (y :: rest)[r] ≠ k := fun h ↦ hk_not (h ▸ List.getElem_mem hr1)
      exact (squareMatrixMutation_apply_eq_of_zero huk hvk (Or.inr hBkv)).trans
        (hB_zero (r + 2) (s' + 3) (by simp; omega) (by omega))
  · simp only [companionPathPosCount_cons_cons]
    have htail : companionPathPosCount A' (y :: rest) = companionPathPosCount A (y :: rest) := by
      rw [companionPathPosCount_def, companionPathPosCount_def]
      refine List.countP_congr fun ⟨u, v⟩ huv ↦ ?_
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp huv
      have hidx_r : idx < rest.length := by simpa [List.length_zip, List.length_tail] using hidx
      have hidx_y : idx < (y :: rest).length := by simp; omega
      have hidx_y1 : idx + 1 < (y :: rest).length := by simp; omega
      rw [List.getElem_zip] at hget; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hget
      have huk : (y :: rest)[idx] ≠ k := fun h ↦ hk_not (h ▸ List.getElem_mem hidx_y)
      obtain ⟨hvk, hBkv, -⟩ := hk_rest _ (List.getElem_mem hidx_r)
      have huv_ne : (y :: rest)[idx] ≠ rest[idx] := fun heq ↦ by
        have := (hnd2.getElem_inj_iff (hi := hidx_y) (hj := hidx_y1)).mp heq; omega
      change decide (0 < companionMutation B A k η (y :: rest)[idx] rest[idx]) = true ↔
        decide (0 < A (y :: rest)[idx] rest[idx]) = true
      rw [companionMutation_apply_eq_of_zero huv_ne huk hvk (Or.inr hBkv)]
    have hind : (if 0 < A' x y then (1 : ℕ) else 0) =
        (if 0 < A x k then 1 else 0) + (if 0 < A k y then 1 else 0) :=
      companionMutation_pos_indicator_contract hP hmem η hxk hky hxy hBxy hm
    rw [htail]; omega

/-- **Seven's chordless directed path theorem**: in any pair `(B, A)` of a signed companion
mutation family, every chordless directed path `p` in $\Gamma(B)$ has at most one consecutive edge
with a strictly positive companion entry. -/
theorem IsSignedCompanionMutationFamily.companionPathPosCount_le_one
    (hP : IsSignedCompanionMutationFamily d P) {B A : Matrix I I ℤ} (hmem : P B A)
    {p : List I} (hp : IsChordlessDirectedPath B p) :
    companionPathPosCount A p ≤ 1 := by
  suffices ∀ n : ℕ, ∀ (B A : Matrix I I ℤ) (p : List I),
      P B A → IsChordlessDirectedPath B p → p.length = n → companionPathPosCount A p ≤ 1 from
    this p.length B A p hmem hp rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B A p hBA hp hlen
    match p with
    | [] | [_] | [_, _] => exact companionPathPosCount_le_one_of_length_le_two A (by simp)
    | x :: k :: y :: rest =>
      obtain ⟨B', A', hBA', hp', hcnt⟩ := path_contract_step hP hBA hp
      rw [← hcnt]
      exact ih (x :: y :: rest).length (by simp at hlen ⊢; omega) B' A' _ hBA' hp' rfl

end PathContraction

/-! ### 2. Chordless Cycle Contraction, Admissibility, and Admissible Cuts -/

section CycleContraction

variable {I : Type*} {d : I → ℤ} {P : Matrix I I ℤ → Matrix I I ℤ → Prop}

private theorem zip_rotate_one_rotate (c : List I) (m : ℕ) :
    (c.rotate m).zip ((c.rotate m).rotate 1) = (c.zip (c.rotate 1)).rotate m := by
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
  simp only [List.getElem_zip, List.getElem_rotate, List.length_zip, List.length_rotate, min_self]
  have hmod : ((i + 1) % c.length + m) % c.length = ((i + m) % c.length + 1) % c.length := by
    rw [Nat.add_mod ((i + 1) % c.length), Nat.mod_mod, ← Nat.add_mod,
      Nat.add_mod ((i + m) % c.length), Nat.mod_mod, ← Nat.add_mod, Nat.add_right_comm]
  exact Prod.ext rfl (by simp [hmod])

private theorem mem_zip_rotate_one_rotate_iff (c : List I) (m : ℕ) (p : I × I) :
    p ∈ (c.rotate m).zip ((c.rotate m).rotate 1) ↔ p ∈ c.zip (c.rotate 1) := by
  rw [zip_rotate_one_rotate, List.mem_rotate]

private theorem companionCyclePosCount_rotate (A : Matrix I I ℤ) (c : List I) (m : ℕ) :
    companionCyclePosCount A (c.rotate m) = companionCyclePosCount A c := by
  rw [companionCyclePosCount_def, companionCyclePosCount_def, zip_rotate_one_rotate]
  exact (List.rotate_perm _ m).countP_eq _

private theorem isNonOrientedChordlessCycle_rotate_iff (B : Matrix I I ℤ) (c : List I) (m : ℕ) :
    IsNonOrientedChordlessCycle B (c.rotate m) ↔ IsNonOrientedChordlessCycle B c := by
  simp only [isNonOrientedChordlessCycle_iff, isOrientedChordlessCycle_iff, isChordlessCycle_iff,
    List.length_rotate, List.nodup_rotate, List.mem_rotate, mem_zip_rotate_one_rotate_iff]

private theorem zip_rotate_one_four (x k y z : I) (rest : List I) :
    (x :: k :: y :: z :: rest).zip ((x :: k :: y :: z :: rest).rotate 1) =
      (x, k) :: (k, y) :: (y :: z :: rest).zip ((z :: rest) ++ [x]) := by
  simp [List.rotate_cons_succ, List.rotate_zero]

private theorem zip_rotate_one_three (x y z : I) (rest : List I) :
    (x :: y :: z :: rest).zip ((x :: y :: z :: rest).rotate 1) =
      (x, y) :: (y :: z :: rest).zip ((z :: rest) ++ [x]) := by
  simp [List.rotate_cons_succ, List.rotate_zero]

private theorem mem_tailEdges_props {x k y z : I} {rest : List I}
    (hnd : (x :: k :: y :: z :: rest).Nodup) {u v : I}
    (huv : (u, v) ∈ (y :: z :: rest).zip ((z :: rest) ++ [x])) :
    u ≠ v ∧ u ≠ k ∧ v ≠ k ∧ (u ∈ z :: rest ∨ v ∈ z :: rest) ∧
      ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
  obtain ⟨hx_not, hnd1⟩ := List.nodup_cons.mp hnd
  obtain ⟨hk_not, hnd2⟩ := List.nodup_cons.mp hnd1
  obtain ⟨hy_not, hnd3⟩ := List.nodup_cons.mp hnd2
  have hu_mem : u ∈ y :: z :: rest := (List.of_mem_zip huv).1
  have hv_mem : v ∈ (z :: rest) ++ [x] := (List.of_mem_zip huv).2
  have hvk : v ≠ k := fun h ↦ (List.mem_append.mp (h ▸ hv_mem)).elim
    (fun h1 ↦ hk_not (List.mem_cons_of_mem y h1))
    (fun h2 ↦ hx_not (by simp [List.mem_singleton.mp h2]))
  have hnot_xy : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hx_not (List.mem_cons_of_mem k hu_mem)
    · simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at huv
      rcases huv with ⟨-, rfl⟩ | huv'
      · exact hx_not (by simp)
      · exact hy_not (List.of_mem_zip huv').1
  have hor : u ∈ z :: rest ∨ v ∈ z :: rest := by
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at huv
    exact huv.elim (fun h ↦ Or.inr (h.2 ▸ List.mem_cons_self ..))
      (fun h' ↦ Or.inl (List.of_mem_zip h').1)
  have huv_ne : u ≠ v := by
    simp only [List.cons_append, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at huv
    rcases huv with ⟨rfl, rfl⟩ | huv'
    · exact fun h ↦ hy_not (h ▸ List.mem_cons_self ..)
    · obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp huv'
      have hidx' : idx < (z :: rest).length := by simpa [List.length_zip] using hidx
      have hidx_app : idx < (rest ++ [x]).length := by simp at hidx' ⊢; omega
      rw [List.getElem_zip] at hget; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hget
      intro heq
      rcases Nat.lt_or_ge idx rest.length with hlt | hge
      · have hidx1 : idx + 1 < (z :: rest).length := by simp; omega
        have h1 : (rest ++ [x])[idx]'hidx_app = rest[idx]'hlt := List.getElem_append_left hlt
        have h2 : (z :: rest)[idx + 1]'hidx1 = rest[idx]'hlt := rfl
        rw [h1, ← h2] at heq
        have := (hnd3.getElem_inj_iff (hi := hidx') (hj := hidx1)).mp heq; omega
      · have h1 : (rest ++ [x])[idx]'hidx_app = x := by
          simp [show idx = rest.length by simp at hidx'; omega]
        rw [h1] at heq
        exact hx_not
          (List.mem_cons_of_mem k (List.mem_cons_of_mem y (heq ▸ List.getElem_mem hidx')))
  exact ⟨huv_ne, fun h ↦ hk_not (h ▸ hu_mem), hvk, hor, hnot_xy⟩

private theorem chordless_four_nonadj {B : Matrix I I ℤ} (hB : B.IsSkewSymmetrizer d)
    {x k y z : I} {rest : List I} (hc : IsChordlessCycle B (x :: k :: y :: z :: rest)) :
    B x y = 0 ∧ B y x = 0 ∧ ∀ w ∈ z :: rest, w ≠ k ∧ B k w = 0 ∧ B w k = 0 := by
  obtain ⟨-, hnd, hchord⟩ := (isChordlessCycle_iff B _).mp hc
  obtain ⟨hx_not, hnd1⟩ := List.nodup_cons.mp hnd
  obtain ⟨hk_not, hnd2⟩ := List.nodup_cons.mp hnd1
  have hxy : x ≠ y := fun h ↦ hx_not (by simp [h])
  have hxk : x ≠ k := fun h ↦ hx_not (by simp [h])
  have hky : k ≠ y := fun h ↦ hk_not (by simp [h])
  have hBxy : B x y = 0 := by
    by_contra hne
    have hmem := (hchord x (by simp) y (by simp) hxy).mp hne
    rw [zip_rotate_one_four] at hmem
    rcases hmem with h1 | h2 <;> simp only [List.mem_cons, Prod.mk.injEq] at *
    · rcases h1 with ⟨-, h⟩ | ⟨h, -⟩ | ht
      · exact hky h.symm
      · exact hxk h
      · exact (mem_tailEdges_props hnd ht).2.2.2.2 (Or.inl ⟨rfl, rfl⟩)
    · rcases h2 with ⟨h, -⟩ | ⟨-, h⟩ | ht
      · exact hxy h.symm
      · exact hxy h
      · exact (mem_tailEdges_props hnd ht).2.2.2.2 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨hBxy, hB.apply_eq_zero_iff.mp hBxy, fun w hw ↦ ?_⟩
  have hwk : w ≠ k := fun h ↦ hk_not (List.mem_cons_of_mem y (h ▸ hw))
  have hwx : w ≠ x := fun h ↦ hx_not (List.mem_cons_of_mem k (List.mem_cons_of_mem y (h ▸ hw)))
  have hwy : w ≠ y := fun h ↦ (List.nodup_cons.mp hnd2).1 (h ▸ hw)
  have hBkw : B k w = 0 := by
    by_contra hne
    have hmem := (hchord k (by simp) w (by simp [hw]) hwk.symm).mp hne
    rw [zip_rotate_one_four] at hmem
    rcases hmem with h1 | h2 <;> simp only [List.mem_cons, Prod.mk.injEq] at *
    · exact h1.elim (fun h ↦ hxk h.1.symm) <|
        fun h' ↦ h'.elim (fun h ↦ hwy h.2) (fun ht ↦ (mem_tailEdges_props hnd ht).2.1 rfl)
    · exact h2.elim (fun h ↦ hwx h.1) <|
        fun h' ↦ h'.elim (fun h ↦ hwk h.1) (fun ht ↦ (mem_tailEdges_props hnd ht).2.2.1 rfl)
  exact ⟨hwk, hBkw, hB.apply_eq_zero_iff.mp hBkw⟩

private theorem zero_edge_of_mem_cycle_off {B : Matrix I I ℤ} {x k y z : I} {rest : List I}
    (hk_rest : ∀ w ∈ z :: rest, w ≠ k ∧ B k w = 0 ∧ B w k = 0)
    {u v : I} (hu : u ∈ x :: y :: z :: rest) (hv : v ∈ x :: y :: z :: rest) (huv : u ≠ v)
    (hnot : ¬ ((u = x ∧ v = y) ∨ (u = y ∧ v = x))) : B u k = 0 ∨ B k v = 0 := by
  rcases List.mem_cons.mp hu with rfl | hu1
  · rcases List.mem_cons.mp hv with rfl | hv1; · exact absurd rfl huv
    · exact (List.mem_cons.mp hv1).elim (fun h ↦ absurd (Or.inl ⟨rfl, h⟩) hnot)
        (fun hv2 ↦ Or.inr (hk_rest v hv2).2.1)
  · rcases List.mem_cons.mp hu1 with rfl | hu2
    · rcases List.mem_cons.mp hv with rfl | hv1; · exact absurd (Or.inr ⟨rfl, rfl⟩) hnot
      · exact (List.mem_cons.mp hv1).elim (fun h ↦ absurd h.symm huv)
          (fun hv2 ↦ Or.inr (hk_rest v hv2).2.1)
    · exact Or.inl (hk_rest u hu2).2.2

variable [DecidableEq I]

private theorem companionMutation_countP_tailEdges {B A : Matrix I I ℤ} {x k y z : I}
    {rest : List I} (η : ℤ) (hnd : (x :: k :: y :: z :: rest).Nodup)
    (hk_rest : ∀ w ∈ z :: rest, w ≠ k ∧ B k w = 0 ∧ B w k = 0) :
    ((y :: z :: rest).zip ((z :: rest) ++ [x])).countP
        (fun p ↦ decide (0 < companionMutation B A k η p.1 p.2)) =
      ((y :: z :: rest).zip ((z :: rest) ++ [x])).countP (fun p ↦ decide (0 < A p.1 p.2)) := by
  refine List.countP_congr fun ⟨u, v⟩ hp ↦ ?_
  obtain ⟨huv, huk, hvk, hor, -⟩ := mem_tailEdges_props hnd hp
  change decide (0 < companionMutation B A k η u v) = true ↔ decide (0 < A u v) = true
  rw [companionMutation_apply_eq_of_zero huv huk hvk
    (hor.elim (fun hu ↦ Or.inl (hk_rest u hu).2.2) (fun hv ↦ Or.inr (hk_rest v hv).2.1))]

private theorem cycle_contract_step (hP : IsSignedCompanionMutationFamily d P)
    {B A : Matrix I I ℤ} (hmem : P B A) {x k y z : I} {rest : List I}
    (hc : IsChordlessCycle B (x :: k :: y :: z :: rest)) (hm : 0 < B x k * B k y) :
    ∃ B' A', P B' A' ∧ IsChordlessCycle B' (x :: y :: z :: rest) ∧
      (IsOrientedChordlessCycle B' (x :: y :: z :: rest) ↔
        IsOrientedChordlessCycle B (x :: k :: y :: z :: rest)) ∧
      companionCyclePosCount A' (x :: y :: z :: rest) =
        companionCyclePosCount A (x :: k :: y :: z :: rest) := by
  have hB := (hP.isQuasiCartanCompanion hmem).isSkewSymmetrizer
  obtain ⟨-, hnd, hchord⟩ := (isChordlessCycle_iff B _).mp hc
  obtain ⟨hx_not, hnd1⟩ := List.nodup_cons.mp hnd
  obtain ⟨hk_not, hnd2⟩ := List.nodup_cons.mp hnd1
  have hxk : x ≠ k := fun h ↦ hx_not (by simp [h])
  have hxy : x ≠ y := fun h ↦ hx_not (by simp [h])
  have hky : k ≠ y := fun h ↦ hk_not (by simp [h])
  obtain ⟨hBxy, -, hk_rest⟩ := chordless_four_nonadj hB hc
  obtain ⟨η, -, hmem'⟩ := hP.mutate_mem hmem k
  set B' := squareMatrixMutation B k; set A' := companionMutation B A k η
  have hB' := hB.squareMatrixMutation k
  have hcon := squareMatrixMutation_contract_of_mul_pos hxk hky hBxy hm
  have hB'yx_ne : B' y x ≠ 0 := mt hB'.apply_eq_zero_iff.mpr hcon.2.2
  have hmem_ne_k : ∀ u ∈ x :: y :: z :: rest, u ≠ k := fun u hu ↦
    (List.mem_cons.mp hu).elim (fun h ↦ h ▸ hxk) (fun hu' h ↦ hk_not (h ▸ hu'))
  have hc' : IsChordlessCycle B' (x :: y :: z :: rest) := by
    refine ⟨by simp, List.nodup_cons.mpr ⟨fun h ↦ hx_not (List.mem_cons_of_mem k h), hnd2⟩, ?_⟩
    intro u hu v hv huv
    rw [zip_rotate_one_three]
    by_cases hxy_pair : (u = x ∧ v = y) ∨ (u = y ∧ v = x)
    · rcases hxy_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [B', hcon.2.2]
      · simp [hB'yx_ne]
    · rw [show B' u v = B u v from squareMatrixMutation_apply_eq_of_zero
        (hmem_ne_k u hu) (hmem_ne_k v hv) (zero_edge_of_mem_cycle_off hk_rest hu hv huv hxy_pair)]
      have hmem_c : ∀ w ∈ x :: y :: z :: rest, w ∈ x :: k :: y :: z :: rest := fun w hw ↦
        (List.mem_cons.mp hw).elim (fun h ↦ h ▸ List.mem_cons_self ..)
          (fun hw' ↦ List.mem_cons_of_mem x (List.mem_cons_of_mem k hw'))
      rw [hchord u (hmem_c u hu) v (hmem_c v hv) huv, zip_rotate_one_four]
      simp [hmem_ne_k u hu, hmem_ne_k v hv,
        show ¬ (u = x ∧ v = y) from fun h ↦ hxy_pair (Or.inl h),
        show ¬ (v = x ∧ u = y) from fun h ↦ hxy_pair (Or.inr ⟨h.2, h.1⟩)]
  have hor_iff : IsOrientedChordlessCycle B' (x :: y :: z :: rest) ↔
      IsOrientedChordlessCycle B (x :: k :: y :: z :: rest) := by
    rw [isOrientedChordlessCycle_iff, isOrientedChordlessCycle_iff, zip_rotate_one_three,
      zip_rotate_one_four]
    simp only [hc', hc, true_and, List.forall_mem_cons, hasDiagramArrow_iff]
    have hfwd : 0 < B' x y ↔ 0 < B x k ∧ 0 < B k y := by
      rw [hcon.1]
      exact ⟨fun h ↦ ⟨h, (mul_pos_iff.mp hm).elim (·.2) (fun h' ↦ absurd h h'.1.not_gt)⟩, (·.1)⟩
    have hbwd : 0 < B' y x ↔ 0 < B k x ∧ 0 < B y k := by
      rw [hB'.apply_pos_iff, hcon.2.1, hB.apply_pos_iff, hB.apply_pos_iff]
      exact ⟨fun h ↦ ⟨h, (mul_pos_iff.mp hm).elim (fun h' ↦ absurd h h'.1.not_gt) (·.2)⟩, (·.1)⟩
    have ht1 : (∀ p ∈ (y :: z :: rest).zip ((z :: rest) ++ [x]), 0 < B' p.1 p.2) ↔
        ∀ p ∈ (y :: z :: rest).zip ((z :: rest) ++ [x]), 0 < B p.1 p.2 :=
      forall₂_congr fun ⟨u, v⟩ hp ↦ by
        obtain ⟨-, huk, hvk, hor, -⟩ := mem_tailEdges_props hnd hp
        rw [show B' u v = B u v from squareMatrixMutation_apply_eq_of_zero huk hvk
          (hor.elim (fun hu ↦ Or.inl (hk_rest u hu).2.2) (fun hv ↦ Or.inr (hk_rest v hv).2.1))]
    have ht2 : (∀ p ∈ (y :: z :: rest).zip ((z :: rest) ++ [x]), 0 < B' p.2 p.1) ↔
        ∀ p ∈ (y :: z :: rest).zip ((z :: rest) ++ [x]), 0 < B p.2 p.1 :=
      forall₂_congr fun ⟨u, v⟩ hp ↦ by
        obtain ⟨-, huk, hvk, hor, -⟩ := mem_tailEdges_props hnd hp
        rw [show B' v u = B v u from squareMatrixMutation_apply_eq_of_zero hvk huk
          (hor.elim (fun hu ↦ Or.inr (hk_rest u hu).2.1) (fun hv ↦ Or.inl (hk_rest v hv).2.2))]
    rw [hfwd, hbwd, ht1, ht2, and_assoc, and_assoc]
  refine ⟨B', A', hmem', hc', hor_iff, ?_⟩
  rw [companionCyclePosCount_def, companionCyclePosCount_def, zip_rotate_one_three,
    zip_rotate_one_four, List.countP_cons, List.countP_cons, List.countP_cons,
    companionMutation_countP_tailEdges η hnd hk_rest]
  have hind : (if 0 < A' x y then (1 : ℕ) else 0) =
      (if 0 < A x k then 1 else 0) + (if 0 < A k y then 1 else 0) :=
    companionMutation_pos_indicator_contract hP hmem η hxk hky hxy hBxy hm
  simp only [decide_eq_true_eq]; omega

private theorem triangle_count_mod_two_of_sign_prod {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) :
    ((if 0 < a then (1 : ℕ) else 0) + (if 0 < b then 1 else 0) + (if 0 < c then 1 else 0)) % 2 =
      if Int.sign c * Int.sign a * Int.sign b = 1 then 1 else 0 := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2 <;>
    rcases lt_or_gt_of_ne hc with h3 | h3 <;>
    simp [h1, h2, h3, h1.not_gt, h2.not_gt, h3.not_gt, Int.sign_eq_one_of_pos,
      Int.sign_eq_neg_one_of_neg]

private theorem oriented_triangle_posCount_eq_one (hP : IsSignedCompanionMutationFamily d P)
    {B A : Matrix I I ℤ} (hmem : P B A) {u k w : I}
    (hc : IsOrientedChordlessCycle B [u, k, w]) :
    companionCyclePosCount A [u, k, w] = 1 := by
  have hQ := hP.isQuasiCartanCompanion hmem; have hB := hQ.isSkewSymmetrizer
  obtain ⟨⟨-, hnd, -⟩, hor⟩ := (isOrientedChordlessCycle_iff B _).mp hc
  have huk : u ≠ k := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
  have huw : u ≠ w := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
  have hkw : k ≠ w := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
  have hsigns : 0 < B u k * B k w ∧ B u w ≠ 0 ∧ -Int.sign (B u w) * Int.sign (B u k) = 1 := by
    rcases hor with hfwd | hbwd
    · have h1 : 0 < B u k := hfwd (u, k) (by simp [List.rotate_cons_succ])
      have h2 : 0 < B k w := hfwd (k, w) (by simp [List.rotate_cons_succ])
      have h3' : B u w < 0 := hB.apply_pos_iff.mp (hfwd (w, u) (by simp [List.rotate_cons_succ]))
      exact ⟨mul_pos h1 h2, h3'.ne, by
        rw [Int.sign_eq_neg_one_of_neg h3', Int.sign_eq_one_of_pos h1]; rfl⟩
    · have h1' : B u k < 0 := hB.apply_pos_iff.mp (hbwd (u, k) (by simp [List.rotate_cons_succ]))
      have h2' : B k w < 0 := hB.apply_pos_iff.mp (hbwd (k, w) (by simp [List.rotate_cons_succ]))
      have h3 : 0 < B u w := hbwd (w, u) (by simp [List.rotate_cons_succ])
      exact ⟨mul_pos_of_neg_of_neg h1' h2', h3.ne', by
        rw [Int.sign_eq_one_of_pos h3, Int.sign_eq_neg_one_of_neg h1']; rfl⟩
  have htri := hP.triangle_sign_identity hmem huk hkw huw hsigns.1 hsigns.2.1
  rw [hsigns.2.2] at htri
  have hmod := triangle_count_mod_two_of_sign_prod
    (isQuasiCartanCompanion_apply_ne_zero hQ huk (left_ne_zero_of_mul hsigns.1.ne'))
    (isQuasiCartanCompanion_apply_ne_zero hQ hkw (right_ne_zero_of_mul hsigns.1.ne'))
    (isQuasiCartanCompanion_apply_ne_zero hQ huw hsigns.2.1)
  rw [htri] at hmod; simp only [ite_true] at hmod
  have hnot := hP.not_both_pos_of_mul_pos hmem hsigns.1
  simp only [companionCyclePosCount_def, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.countP_cons, List.countP_nil,
    decide_eq_true_eq, hQ.apply_pos_iff (i := w) (j := u)]
  by_cases h1 : 0 < A u k <;> by_cases h2 : 0 < A k w
  · exact absurd ⟨h1, h2⟩ hnot
  · by_cases h3 : 0 < A u w <;> simp [h1, h2, h3] at hmod ⊢
  · by_cases h3 : 0 < A u w <;> simp [h1, h2, h3] at hmod ⊢
  · by_cases h3 : 0 < A u w <;> simp [h1, h2, h3] at hmod ⊢

/-- **Seven's oriented chordless cycle theorem**: in any pair `(B, A)` of a signed companion
mutation family, every oriented chordless cycle `c` of `B` has exactly one positive companion
entry. -/
theorem IsSignedCompanionMutationFamily.companionCyclePosCount_eq_one
    (hP : IsSignedCompanionMutationFamily d P) {B A : Matrix I I ℤ} (hmem : P B A)
    {c : List I} (hc : IsOrientedChordlessCycle B c) :
    companionCyclePosCount A c = 1 := by
  suffices ∀ n : ℕ, ∀ (B A : Matrix I I ℤ) (c : List I),
      P B A → IsOrientedChordlessCycle B c → c.length = n → companionCyclePosCount A c = 1 from
    this c.length B A c hmem hc rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B A c hBA hc hlen
    have hB := (hP.isQuasiCartanCompanion hBA).isSkewSymmetrizer
    have h3 : 3 ≤ c.length := ((isOrientedChordlessCycle_iff B c).mp hc).1.1
    match c with
    | [] | [_] | [_, _] => simp at h3
    | [_, _, _] => exact oriented_triangle_posCount_eq_one hP hBA hc
    | x :: k :: y :: z :: rest =>
      have hm : 0 < B x k * B k y := by
        rcases ((isOrientedChordlessCycle_iff B _).mp hc).2 with hfwd | hbwd
        · exact mul_pos (hfwd (x, k) (by simp [List.rotate_cons_succ]))
            (hfwd (k, y) (by simp [List.rotate_cons_succ]))
        · exact mul_pos_of_neg_of_neg
            (hB.apply_pos_iff.mp (hbwd (x, k) (by simp [List.rotate_cons_succ])))
            (hB.apply_pos_iff.mp (hbwd (k, y) (by simp [List.rotate_cons_succ])))
      obtain ⟨B', A', hBA', -, hor_iff, hcnt⟩ :=
        cycle_contract_step hP hBA ((isOrientedChordlessCycle_iff B _).mp hc).1 hm
      rw [← hcnt]
      exact ih (x :: y :: z :: rest).length (by simp at hlen ⊢; omega) B' A' _ hBA' (hor_iff.mpr hc)
        rfl

private theorem nonoriented_triangle_even_of_mul_pos (hP : IsSignedCompanionMutationFamily d P)
    {B A : Matrix I I ℤ} (hmem : P B A) {u k w : I}
    (hnd : ([u, k, w] : List I).Nodup) (hm : 0 < B u k * B k w) (hopp : B u k * B w u < 0) :
    Even (companionCyclePosCount A [u, k, w]) := by
  have hQ := hP.isQuasiCartanCompanion hmem; have hB := hQ.isSkewSymmetrizer
  have huk : u ≠ k := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
  have huw : u ≠ w := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
  have hkw : k ≠ w := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
  have hBuw_ne : B u w ≠ 0 := mt hB.apply_eq_zero_iff.mp (right_ne_zero_of_mul hopp.ne)
  have hrhs : -Int.sign (B u w) * Int.sign (B u k) = -1 := by
    rcases mul_neg_iff.mp hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Int.sign_eq_one_of_pos (hB.apply_pos_iff.mpr h2), Int.sign_eq_one_of_pos h1]; rfl
    · rw [Int.sign_eq_neg_one_of_neg (hB.apply_pos_iff.mp h2), Int.sign_eq_neg_one_of_neg h1]; rfl
  have htri := hP.triangle_sign_identity hmem huk hkw huw hm hBuw_ne
  rw [hrhs] at htri
  have hmod := triangle_count_mod_two_of_sign_prod
    (isQuasiCartanCompanion_apply_ne_zero hQ huk (left_ne_zero_of_mul hm.ne'))
    (isQuasiCartanCompanion_apply_ne_zero hQ hkw (right_ne_zero_of_mul hm.ne'))
    (isQuasiCartanCompanion_apply_ne_zero hQ huw hBuw_ne)
  rw [htri] at hmod; simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false] at hmod
  simp only [companionCyclePosCount_def, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.countP_cons, List.countP_nil,
    decide_eq_true_eq, hQ.apply_pos_iff (i := w) (j := u), Nat.even_iff]
  omega

private theorem nonoriented_triangle_even (hP : IsSignedCompanionMutationFamily d P)
    {B A : Matrix I I ℤ} (hmem : P B A) {u v w : I}
    (hc : IsNonOrientedChordlessCycle B [u, v, w]) :
    Even (companionCyclePosCount A [u, v, w]) := by
  have hB := (hP.isQuasiCartanCompanion hmem).isSkewSymmetrizer
  obtain ⟨hcyc, hnotor⟩ := (isNonOrientedChordlessCycle_iff B _).mp hc
  obtain ⟨-, hnd, hchord⟩ := (isChordlessCycle_iff B _).mp hcyc
  have huv : u ≠ v := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
  have huw : u ≠ w := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
  have hvw : v ≠ w := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
  have hnd1 : ([v, w, u] : List I).Nodup := by simp [hvw, huv.symm, huw.symm]
  have hnd2 : ([w, u, v] : List I).Nodup := by simp [huw.symm, hvw.symm, huv]
  have hBuv : B u v ≠ 0 :=
    (hchord u (by simp) v (by simp) huv).mpr (Or.inl (by simp [List.rotate_cons_succ]))
  have hBvw : B v w ≠ 0 :=
    (hchord v (by simp) w (by simp) hvw).mpr (Or.inl (by simp [List.rotate_cons_succ]))
  have hBwu : B w u ≠ 0 :=
    (hchord w (by simp) u (by simp) huw.symm).mpr (Or.inl (by simp [List.rotate_cons_succ]))
  rcases lt_or_gt_of_ne hBuv with h1 | h1 <;> rcases lt_or_gt_of_ne hBvw with h2 | h2 <;>
    rcases lt_or_gt_of_ne hBwu with h3 | h3
  · exact absurd ⟨hcyc, Or.inr fun p hp ↦ by
      simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
        List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> exact hB.apply_pos_iff.mpr ‹_›⟩ hnotor
  · exact nonoriented_triangle_even_of_mul_pos hP hmem hnd
      (mul_pos_of_neg_of_neg h1 h2) (mul_neg_of_neg_of_pos h1 h3)
  · rw [← companionCyclePosCount_rotate A [u, v, w] 2]; exact nonoriented_triangle_even_of_mul_pos
      hP hmem hnd2 (mul_pos_of_neg_of_neg h3 h1) (mul_neg_of_neg_of_pos h3 h2)
  · rw [← companionCyclePosCount_rotate A [u, v, w] 1]; exact nonoriented_triangle_even_of_mul_pos
      hP hmem hnd1 (mul_pos h2 h3) (mul_neg_of_pos_of_neg h2 h1)
  · rw [← companionCyclePosCount_rotate A [u, v, w] 1]; exact nonoriented_triangle_even_of_mul_pos
      hP hmem hnd1 (mul_pos_of_neg_of_neg h2 h3) (mul_neg_of_neg_of_pos h2 h1)
  · rw [← companionCyclePosCount_rotate A [u, v, w] 2]; exact nonoriented_triangle_even_of_mul_pos
      hP hmem hnd2 (mul_pos h3 h1) (mul_neg_of_pos_of_neg h3 h2)
  · exact nonoriented_triangle_even_of_mul_pos hP hmem hnd
      (mul_pos h1 h2) (mul_neg_of_pos_of_neg h1 h3)
  · exact absurd ⟨hcyc, Or.inl fun p hp ↦ by
      simp only [List.rotate_cons_succ, List.rotate_zero, List.cons_append, List.nil_append,
        List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> assumption⟩ hnotor

private theorem neg_pair_pos_parity {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (n : ℕ) :
    ((n + if 0 < -b then 1 else 0) + if 0 < -a then 1 else 0) % 2 =
      ((n + if 0 < b then 1 else 0) + if 0 < a then 1 else 0) % 2 := by
  rcases lt_or_gt_of_ne ha with h1 | h1 <;> rcases lt_or_gt_of_ne hb with h2 | h2
  · simp only [neg_pos.mpr h1, neg_pos.mpr h2, h1.not_gt, h2.not_gt, ite_true, ite_false]; omega
  · simp only [neg_pos.mpr h1, (neg_lt_zero.mpr h2).not_gt, h1.not_gt, h2, ite_true, ite_false]
  · simp only [(neg_lt_zero.mpr h1).not_gt, neg_pos.mpr h2, h1, h2.not_gt, ite_true, ite_false]
  · simp only [(neg_lt_zero.mpr h1).not_gt, (neg_lt_zero.mpr h2).not_gt, h1, h2, ite_true,
      ite_false]; omega

private theorem alternating_pivot_step (hP : IsSignedCompanionMutationFamily d P)
    {B A : Matrix I I ℤ} (hmem : P B A) {v₀ v₁ v₂ v₃ : I} {rest : List I}
    (hc : IsNonOrientedChordlessCycle B (v₀ :: v₁ :: v₂ :: v₃ :: rest))
    (h12 : B v₀ v₁ * B v₁ v₂ < 0) (h23 : B v₁ v₂ * B v₂ v₃ < 0) :
    ∃ B' A', P B' A' ∧ IsNonOrientedChordlessCycle B' (v₀ :: v₁ :: v₂ :: v₃ :: rest) ∧
      0 < B' v₁ v₂ * B' v₂ v₃ ∧
      (Even (companionCyclePosCount A' (v₀ :: v₁ :: v₂ :: v₃ :: rest)) ↔
        Even (companionCyclePosCount A (v₀ :: v₁ :: v₂ :: v₃ :: rest))) := by
  have hQ := hP.isQuasiCartanCompanion hmem; have hB := hQ.isSkewSymmetrizer
  have hcyc := ((isNonOrientedChordlessCycle_iff B _).mp hc).1
  obtain ⟨-, hnd, hchord⟩ := (isChordlessCycle_iff B _).mp hcyc
  have hv₀₁ : v₀ ≠ v₁ := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
  have hv₁₂ : v₁ ≠ v₂ := fun h ↦ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 (by simp [h])
  obtain ⟨hBv₀₂, hBv₂₀, hv₁_rest⟩ := chordless_four_nonadj hB hcyc
  obtain ⟨η, hη, hmem'⟩ := hP.mutate_mem hmem v₁
  set B' := squareMatrixMutation B v₁; set A' := companionMutation B A v₁ η
  have hB' : B'.IsSkewSymmetrizer d := hB.squareMatrixMutation v₁
  have hB'v₀₂ : B' v₀ v₂ = 0 := by
    change squareMatrixMutation B v₁ v₀ v₂ = 0
    rw [squareMatrixMutation_apply_of_ne hv₀₁ hv₁₂.symm, hBv₀₂, zero_add]
    rcases mul_neg_iff.mp h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [posPart_eq_zero.mpr h2.le, negPart_eq_zero.mpr h1.le]; simp
    · rw [posPart_eq_zero.mpr h1.le, negPart_eq_zero.mpr h2.le]; simp
  have hB'_eq_off : ∀ u ∈ v₀ :: v₁ :: v₂ :: v₃ :: rest, ∀ v ∈ v₀ :: v₁ :: v₂ :: v₃ :: rest,
      u ≠ v₁ → v ≠ v₁ → B' u v = B u v := by
    intro u hu v hv hu1 hv1
    by_cases hpair : (u = v₀ ∧ v = v₂) ∨ (u = v₂ ∧ v = v₀)
    · rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hB'v₀₂, hBv₀₂]
      · rw [hB'.apply_eq_zero_iff.mp hB'v₀₂, hBv₂₀]
    · by_cases huv : u = v
      · subst huv; rw [hB'.apply_self, hB.apply_self]
      · have hdrop : ∀ w ∈ v₀ :: v₁ :: v₂ :: v₃ :: rest, w ≠ v₁ → w ∈ v₀ :: v₂ :: v₃ :: rest :=
          fun w hw hw1 ↦ (List.mem_cons.mp hw).elim (fun h ↦ h ▸ List.mem_cons_self ..)
            (fun h ↦ List.mem_cons_of_mem v₀ ((List.mem_cons.mp h).resolve_left hw1))
        exact squareMatrixMutation_apply_eq_of_zero hu1 hv1
          (zero_edge_of_mem_cycle_off hv₁_rest (hdrop u hu hu1) (hdrop v hv hv1) huv hpair)
  have hcyc' : IsChordlessCycle B' (v₀ :: v₁ :: v₂ :: v₃ :: rest) := by
    refine ⟨by simp, hnd, fun u hu v hv huv ↦ ?_⟩
    have hne_iff : B' u v ≠ 0 ↔ B u v ≠ 0 := by
      by_cases hu1 : u = v₁; · subst hu1; simp [B']
      · by_cases hv1 : v = v₁; · subst hv1; simp [B']
        · rw [hB'_eq_off u hu v hv hu1 hv1]
    rw [hne_iff, hchord u hu v hv huv]
  have hnor' : IsNonOrientedChordlessCycle B' (v₀ :: v₁ :: v₂ :: v₃ :: rest) := by
    refine ⟨hcyc', fun hor ↦ ?_⟩
    have hprod' : B' v₀ v₁ * B' v₁ v₂ < 0 := by simpa [B'] using h12
    rcases ((isOrientedChordlessCycle_iff B' _).mp hor).2 with hfwd | hbwd
    · exact (mul_pos (hfwd (v₀, v₁) (by simp [List.rotate_cons_succ]))
        (hfwd (v₁, v₂) (by simp [List.rotate_cons_succ]))).not_gt hprod'
    · exact (mul_pos_of_neg_of_neg
        (hB'.apply_pos_iff.mp (hbwd (v₀, v₁) (by simp [List.rotate_cons_succ])))
        (hB'.apply_pos_iff.mp (hbwd (v₁, v₂) (by simp [List.rotate_cons_succ])))).not_gt hprod'
  have h23' : 0 < B' v₁ v₂ * B' v₂ v₃ := by
    rw [hB'_eq_off v₂ (by simp) v₃ (by simp) hv₁₂.symm (hv₁_rest v₃ (List.mem_cons_self ..)).1,
      show B' v₁ v₂ = -B v₁ v₂ from squareMatrixMutation_apply_row B v₁ v₂, neg_mul]
    exact neg_pos.mpr h23
  refine ⟨B', A', hmem', hnor', h23', ?_⟩
  rw [companionCyclePosCount_def, companionCyclePosCount_def, zip_rotate_one_four,
    List.countP_cons, List.countP_cons, List.countP_cons, List.countP_cons,
    companionMutation_countP_tailEdges η hnd hv₁_rest, Nat.even_iff, Nat.even_iff]
  have hsign_eq : Int.sign (B v₁ v₀) = Int.sign (B v₁ v₂) := by
    rcases mul_neg_iff.mp h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Int.sign_eq_neg_one_of_neg (hB.apply_pos_iff.mp h1), Int.sign_eq_neg_one_of_neg h2]
    · rw [Int.sign_eq_one_of_pos (hB.apply_pos_iff.mpr h1), Int.sign_eq_one_of_pos h2]
  have hA'01 : A' v₀ v₁ = (η * Int.sign (B v₁ v₂)) * A v₀ v₁ := by
    rw [← hsign_eq]; exact companionMutation_apply_col_of_ne hv₀₁
  have hA'12 : A' v₁ v₂ = (η * Int.sign (B v₁ v₂)) * A v₁ v₂ :=
    companionMutation_apply_row_of_ne hv₁₂.symm
  have hs_pm : η * Int.sign (B v₁ v₂) = 1 ∨ η * Int.sign (B v₁ v₂) = -1 := by
    rcases hη with rfl | rfl <;>
      rcases lt_or_gt_of_ne (right_ne_zero_of_mul h12.ne) with h2 | h2 <;>
      simp [Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos, h2]
  rw [hA'01, hA'12]
  rcases hs_pm with hs | hs
  · rw [hs, one_mul, one_mul]
  · rw [hs, neg_one_mul, neg_one_mul]; simp only [decide_eq_true_eq]
    rw [neg_pair_pos_parity
      (isQuasiCartanCompanion_apply_ne_zero hQ hv₀₁ (left_ne_zero_of_mul h12.ne))
      (isQuasiCartanCompanion_apply_ne_zero hQ hv₁₂ (right_ne_zero_of_mul h12.ne))]

private theorem nonoriented_rotate_contract_step (hP : IsSignedCompanionMutationFamily d P)
    {B A : Matrix I I ℤ} (hmem : P B A) {v₀ v₁ v₂ v₃ : I} {rest : List I}
    (hc : IsNonOrientedChordlessCycle B (v₀ :: v₁ :: v₂ :: v₃ :: rest))
    (h23 : 0 < B v₁ v₂ * B v₂ v₃) :
    ∃ B' A' c', P B' A' ∧ IsNonOrientedChordlessCycle B' c' ∧
      c'.length = (v₀ :: v₁ :: v₂ :: v₃ :: rest).length - 1 ∧
      companionCyclePosCount A' c' =
        companionCyclePosCount A (v₀ :: v₁ :: v₂ :: v₃ :: rest) := by
  have hrot := (isNonOrientedChordlessCycle_rotate_iff B (v₀ :: v₁ :: v₂ :: v₃ :: rest) 1).mpr hc
  have hrot_eq : (v₀ :: v₁ :: v₂ :: v₃ :: rest).rotate 1 = v₁ :: v₂ :: v₃ :: (rest ++ [v₀]) := by
    simp [List.rotate_cons_succ, List.rotate_zero]
  rw [hrot_eq] at hrot
  cases htail : rest ++ [v₀] with
  | nil => exact absurd htail (List.append_ne_nil_of_right_ne_nil rest (List.cons_ne_nil _ _))
  | cons z rest' =>
    rw [htail] at hrot
    obtain ⟨B', A', hBA', hcyc', hor_iff, hcnt⟩ :=
      cycle_contract_step hP hmem ((isNonOrientedChordlessCycle_iff B _).mp hrot).1 h23
    refine ⟨B', A', v₁ :: v₃ :: z :: rest', hBA',
      ⟨hcyc', fun hor' ↦ ((isNonOrientedChordlessCycle_iff B _).mp hrot).2 (hor_iff.mp hor')⟩,
      ?_, by rw [hcnt, ← htail, ← hrot_eq, companionCyclePosCount_rotate]⟩
    have hlen_tail : (z :: rest').length = rest.length + 1 := by
      rw [← htail, List.length_append]; simp
    simp at hlen_tail ⊢; omega

/-- **Seven's non-oriented chordless cycle theorem**: in any pair `(B, A)` of a signed companion
mutation family, every non-oriented chordless cycle `c` of `B` has an even number of positive
companion entries. -/
theorem IsSignedCompanionMutationFamily.even_companionCyclePosCount
    (hP : IsSignedCompanionMutationFamily d P) {B A : Matrix I I ℤ} (hmem : P B A)
    {c : List I} (hc : IsNonOrientedChordlessCycle B c) :
    Even (companionCyclePosCount A c) := by
  suffices ∀ n : ℕ, ∀ (B A : Matrix I I ℤ) (c : List I),
      P B A → IsNonOrientedChordlessCycle B c → c.length = n →
      Even (companionCyclePosCount A c) from
    this c.length B A c hmem hc rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B A c hBA hc hlen
    have hcyc := ((isNonOrientedChordlessCycle_iff B c).mp hc).1
    have h3 : 3 ≤ c.length := hcyc.1
    match c with
    | [] | [_] | [_, _] => simp at h3
    | [_, _, _] => exact nonoriented_triangle_even hP hBA hc
    | v₀ :: v₁ :: v₂ :: v₃ :: rest =>
      by_cases h12 : 0 < B v₀ v₁ * B v₁ v₂
      · obtain ⟨B', A', hBA', hcyc', hor_iff, hcnt⟩ := cycle_contract_step hP hBA hcyc h12
        rw [← hcnt]
        exact ih (v₀ :: v₂ :: v₃ :: rest).length (by simp at hlen ⊢; omega) B' A' _ hBA'
          ⟨hcyc', fun hor' ↦ ((isNonOrientedChordlessCycle_iff B _).mp hc).2 (hor_iff.mp hor')⟩ rfl
      · by_cases h23 : 0 < B v₁ v₂ * B v₂ v₃
        · obtain ⟨B', A', c', hBA', hc', hlen', hcnt⟩ :=
            nonoriented_rotate_contract_step hP hBA hc h23
          rw [← hcnt]
          exact ih c'.length (by simp at hlen hlen' ⊢; omega) B' A' c' hBA' hc' rfl
        · obtain ⟨-, hnd, hchord⟩ := (isChordlessCycle_iff B _).mp hcyc
          have hnd1 := (List.nodup_cons.mp hnd).2; have hnd2 := (List.nodup_cons.mp hnd1).2
          have hB01 : B v₀ v₁ ≠ 0 := (hchord v₀ (by simp) v₁ (by simp)
            fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])).mpr
              (Or.inl (by simp [List.rotate_cons_succ]))
          have hB12 : B v₁ v₂ ≠ 0 := (hchord v₁ (by simp) v₂ (by simp)
            fun h ↦ (List.nodup_cons.mp hnd1).1 (by simp [h])).mpr
              (Or.inl (by simp [List.rotate_cons_succ]))
          have hB23 : B v₂ v₃ ≠ 0 := (hchord v₂ (by simp) v₃ (by simp)
            fun h ↦ (List.nodup_cons.mp hnd2).1 (by simp [h])).mpr
              (Or.inl (by simp [List.rotate_cons_succ]))
          obtain ⟨B₁, A₁, hBA₁, hc₁, h23₁, hev_iff⟩ := alternating_pivot_step hP hBA hc
            (lt_of_le_of_ne (not_lt.mp h12) (mul_ne_zero hB01 hB12))
            (lt_of_le_of_ne (not_lt.mp h23) (mul_ne_zero hB12 hB23))
          obtain ⟨B₂, A₂, c₂, hBA₂, hc₂, hlen₂, hcnt₂⟩ :=
            nonoriented_rotate_contract_step hP hBA₁ hc₁ h23₁
          rw [← hev_iff, ← hcnt₂]
          exact ih c₂.length (by simp at hlen hlen₂ ⊢; omega) B₂ A₂ c₂ hBA₂ hc₂ rfl

/-- Every pair `(B, A)` in a signed companion mutation family yields an admissible quasi-Cartan
companion `A` of `(B, d)`. -/
theorem IsSignedCompanionMutationFamily.isAdmissibleQuasiCartanCompanion
    (hP : IsSignedCompanionMutationFamily d P) {B A : Matrix I I ℤ} (hmem : P B A) :
    IsAdmissibleQuasiCartanCompanion B A d where
  isQuasiCartanCompanion := hP.isQuasiCartanCompanion hmem
  odd_of_isOrientedChordlessCycle hc := by
    rw [IsSignedCompanionMutationFamily.companionCyclePosCount_eq_one hP hmem hc]
    exact odd_one
  even_of_isNonOrientedChordlessCycle hc :=
    IsSignedCompanionMutationFamily.even_companionCyclePosCount hP hmem hc

/-- Every pair `(B, A)` in a signed companion mutation family has an admissible positive companion
cut `companionPosCut B A`. -/
theorem IsSignedCompanionMutationFamily.isAdmissibleCut_companionPosCut
    (hP : IsSignedCompanionMutationFamily d P) {B A : Matrix I I ℤ} (hmem : P B A) :
    IsAdmissibleCut B (companionPosCut B A) :=
  (isAdmissibleCut_companionPosCut_iff (hP.isQuasiCartanCompanion hmem)).mpr
    ⟨fun _ hc ↦ IsSignedCompanionMutationFamily.companionCyclePosCount_eq_one hP hmem hc,
      fun _ hc ↦ IsSignedCompanionMutationFamily.even_companionCyclePosCount hP hmem hc⟩

end CycleContraction

/-! ### 3. Transfer to Real-Root `Y`-Seed Patterns -/

section RealRootTransfer

variable {I : Type*} [Fintype I] [DecidableEq I] {B₀ : Matrix I I ℤ} {d : I → ℤ}

/-- At any word `w`, `canonicalYSeedCompanion B₀ w` has at most one positive entry along every
chordless directed path of `matrixAtWord B₀ w`. -/
theorem HasRealRootYSeedPattern.companionPathPosCount_le_one (h : HasRealRootYSeedPattern B₀ d)
    (w : List I) {p : List I} (hp : IsChordlessDirectedPath (matrixAtWord B₀ w) p) :
    companionPathPosCount (canonicalYSeedCompanion B₀ w) p ≤ 1 :=
  IsSignedCompanionMutationFamily.companionPathPosCount_le_one
    (HasRealRootYSeedPattern.isSignedCompanionMutationFamily h)
    (isReachableYSeedCompanionPair_word B₀ w) hp

/-- At any word `w`, `canonicalYSeedCompanion B₀ w` has exactly one positive entry on every
oriented chordless cycle of `matrixAtWord B₀ w`. -/
theorem HasRealRootYSeedPattern.companionCyclePosCount_eq_one (h : HasRealRootYSeedPattern B₀ d)
    (w : List I) {c : List I} (hc : IsOrientedChordlessCycle (matrixAtWord B₀ w) c) :
    companionCyclePosCount (canonicalYSeedCompanion B₀ w) c = 1 :=
  IsSignedCompanionMutationFamily.companionCyclePosCount_eq_one
    (HasRealRootYSeedPattern.isSignedCompanionMutationFamily h)
    (isReachableYSeedCompanionPair_word B₀ w) hc

/-- At any word `w`, `canonicalYSeedCompanion B₀ w` has an even number of positive entries on
every non-oriented chordless cycle of `matrixAtWord B₀ w`. -/
theorem HasRealRootYSeedPattern.even_companionCyclePosCount (h : HasRealRootYSeedPattern B₀ d)
    (w : List I) {c : List I} (hc : IsNonOrientedChordlessCycle (matrixAtWord B₀ w) c) :
    Even (companionCyclePosCount (canonicalYSeedCompanion B₀ w) c) :=
  IsSignedCompanionMutationFamily.even_companionCyclePosCount
    (HasRealRootYSeedPattern.isSignedCompanionMutationFamily h)
    (isReachableYSeedCompanionPair_word B₀ w) hc

/-- For a real-root `Y`-seed pattern `(B₀, d)`, `canonicalYSeedCompanion B₀ w` is an admissible
quasi-Cartan companion of `(matrixAtWord B₀ w, d)` at every word `w`. -/
theorem HasRealRootYSeedPattern.isAdmissibleQuasiCartanCompanion (h : HasRealRootYSeedPattern B₀ d)
    (w : List I) :
    IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w) d :=
  IsSignedCompanionMutationFamily.isAdmissibleQuasiCartanCompanion
    (HasRealRootYSeedPattern.isSignedCompanionMutationFamily h)
    (isReachableYSeedCompanionPair_word B₀ w)

/-- For a real-root `Y`-seed pattern `(B₀, d)`, the positive companion edge set of
`canonicalYSeedCompanion B₀ w` is an admissible cut of `matrixAtWord B₀ w`. -/
theorem HasRealRootYSeedPattern.isAdmissibleCut_companionPosCut (h : HasRealRootYSeedPattern B₀ d)
    (w : List I) :
    IsAdmissibleCut (matrixAtWord B₀ w)
      (companionPosCut (matrixAtWord B₀ w) (canonicalYSeedCompanion B₀ w)) :=
  IsSignedCompanionMutationFamily.isAdmissibleCut_companionPosCut
    (HasRealRootYSeedPattern.isSignedCompanionMutationFamily h)
    (isReachableYSeedCompanionPair_word B₀ w)

/-- Every admissible quasi-Cartan companion `A'` of `(matrixAtWord B₀ w, d)` differs from
`canonicalYSeedCompanion B₀ w` by a simultaneous row-and-column sign flip $D_\sigma A D_\sigma$. -/
theorem HasRealRootYSeedPattern.exists_companionTupleSignFlip_eq (h : HasRealRootYSeedPattern B₀ d)
    (w : List I) {A' : Matrix I I ℤ}
    (hA' : IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) A' d) :
    ∃ σ : I → ℤ, (∀ i : I, σ i = 1 ∨ σ i = -1) ∧
      companionTupleSignFlip σ (canonicalYSeedCompanion B₀ w) = A' :=
  exists_companionTupleSignFlip_eq_of_isAdmissible (h.isAdmissibleQuasiCartanCompanion w) hA'

/-- Every admissible quasi-Cartan companion `A'` of `(matrixAtWord B₀ w, d)` is obtained from
`canonicalYSeedCompanion B₀ w` by a duplicate-free finite sequence of vertex sign flips. -/
theorem HasRealRootYSeedPattern.exists_companionSignFlipSeq_eq (h : HasRealRootYSeedPattern B₀ d)
    (w : List I) {A' : Matrix I I ℤ}
    (hA' : IsAdmissibleQuasiCartanCompanion (matrixAtWord B₀ w) A' d) :
    ∃ ks : List I, ks.Nodup ∧ companionSignFlipSeq (canonicalYSeedCompanion B₀ w) ks = A' :=
  exists_companionSignFlipSeq_eq_of_isAdmissible (h.isAdmissibleQuasiCartanCompanion w) hA'

end RealRootTransfer

/-! ### 4. Seven's Non-Skew-Symmetric Rank-4 Obstruction Matrix -/

section NonSkewSymmObstruction

/-- **Seven's non-skew-symmetric rank-$4$ obstruction exchange matrix** on `Fin 4`,
skew-symmetrized by $d = (1, 1, 2, 1)$ with oriented $3$-cycle $0 \to 1 \to 2 \to 0$ and arrows
$3 \to 0$, $3 \to 1$, $3 \to 2$. -/
def sevenNonSkewSymmMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 1, -2, -1], ![-1, 0, 2, -1], ![1, -1, 0, -1], ![1, 1, 2, 0]]

theorem sevenNonSkewSymmMatrix_def :
    sevenNonSkewSymmMatrix =
      Matrix.of ![![0, 1, -2, -1], ![-1, 0, 2, -1], ![1, -1, 0, -1], ![1, 1, 2, 0]] := rfl

@[simp, grind =]
theorem sevenNonSkewSymmMatrix_apply (i j : Fin 4) :
    sevenNonSkewSymmMatrix i j =
      ![![0, 1, -2, -1], ![-1, 0, 2, -1], ![1, -1, 0, -1], ![1, 1, 2, 0]] i j := rfl

/-- Seven's non-skew-symmetric rank-$4$ obstruction matrix is skew-symmetrized by
$d = (1, 1, 2, 1)$. -/
theorem isSkewSymmetrizer_sevenNonSkewSymmMatrix :
    sevenNonSkewSymmMatrix.IsSkewSymmetrizer ![1, 1, 2, 1] :=
  ⟨by decide, by decide⟩

/-- Seven's rank-$4$ obstruction matrix `sevenNonSkewSymmMatrix` is genuinely non-skew-symmetric
(it is not skew-symmetrized by the constant weight $(1, 1, 1, 1)$). -/
theorem not_isSkewSymmetrizer_one_sevenNonSkewSymmMatrix :
    ¬ sevenNonSkewSymmMatrix.IsSkewSymmetrizer (fun _ ↦ 1) := by
  intro h; have h12 := h.2 1 2; simp [sevenNonSkewSymmMatrix] at h12

/-- Seven's non-skew-symmetric rank-$4$ obstruction matrix is not acyclic, since
$0 \to 1 \to 2 \to 0$ is a directed cycle. -/
theorem not_isAcyclicDiagram_sevenNonSkewSymmMatrix :
    ¬ IsAcyclicDiagram sevenNonSkewSymmMatrix := fun h ↦ by
  have h1 : HasDiagramArrow sevenNonSkewSymmMatrix 0 1 := by decide
  have h2 : HasDiagramArrow sevenNonSkewSymmMatrix 1 2 := by decide
  exact h 0 (((Relation.TransGen.single h1).tail h2).tail (by decide))

/-- **Seven's non-skew-symmetric obstruction theorem**: `sevenNonSkewSymmMatrix` admits no
admissible quasi-Cartan companion for any integer matrix `A` and weight family `d`. -/
theorem not_isAdmissibleQuasiCartanCompanion_sevenNonSkewSymmMatrix
    (A : Matrix (Fin 4) (Fin 4) ℤ) (d : Fin 4 → ℤ) :
    ¬ IsAdmissibleQuasiCartanCompanion sevenNonSkewSymmMatrix A d := by
  intro hadm
  have hodd3 := hadm.odd_of_isOrientedChordlessCycle (c := [0, 1, 2]) (by decide)
  have hev2 := hadm.even_of_isNonOrientedChordlessCycle (c := [0, 1, 3]) (by decide)
  have hev0 := hadm.even_of_isNonOrientedChordlessCycle (c := [1, 2, 3]) (by decide)
  have hev1 := hadm.even_of_isNonOrientedChordlessCycle (c := [2, 0, 3]) (by decide)
  have hsym (i j : Fin 4) :
      (if decide (0 < A i j) = true then 1 else 0) =
        (if decide (0 < A j i) = true then 1 else 0) := by
    simp only [decide_eq_true_eq, hadm.isQuasiCartanCompanion.apply_pos_iff (i := i) (j := j)]
  simp only [companionCyclePosCount_def, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.countP_cons, List.countP_nil,
    Nat.odd_iff, Nat.even_iff] at hodd3 hev2 hev0 hev1
  rw [hsym 3 0] at hev2; rw [hsym 3 1] at hev0; rw [hsym 3 2] at hev1; omega

/-- Seven's non-skew-symmetric rank-$4$ obstruction matrix admits no admissible cut
$C \subseteq \mathrm{Sym}^2(\mathrm{Fin}\, 4)$. -/
theorem not_isAdmissibleCut_sevenNonSkewSymmMatrix (C : Set (Sym2 (Fin 4))) :
    ¬ IsAdmissibleCut sevenNonSkewSymmMatrix C := by
  intro hC
  have h1 := hC.eq_one_of_isOrientedChordlessCycle (c := [0, 1, 2]) (by decide)
  have hev2 := hC.even_of_isNonOrientedChordlessCycle (c := [0, 1, 3]) (by decide)
  have hev0 := hC.even_of_isNonOrientedChordlessCycle (c := [1, 2, 3]) (by decide)
  have hev1 := hC.even_of_isNonOrientedChordlessCycle (c := [2, 0, 3]) (by decide)
  simp only [cycleCutCount_def, List.rotate_cons_succ, List.rotate_zero, List.cons_append,
    List.nil_append, List.zip_cons_cons, List.zip_nil_right, List.countP_cons, List.countP_nil,
    Nat.even_iff] at h1 hev2 hev0 hev1
  rw [Sym2.eq_swap (a := (3 : Fin 4)) (b := 0)] at hev2
  rw [Sym2.eq_swap (a := (3 : Fin 4)) (b := 1)] at hev0
  rw [Sym2.eq_swap (a := (3 : Fin 4)) (b := 2)] at hev1
  omega

/-- Unconditional obstruction: Seven's non-skew-symmetric rank-$4$ matrix `sevenNonSkewSymmMatrix`
fails `HasRealRootYSeedPattern` for every weight family `d : Fin 4 → ℤ`. -/
theorem not_hasRealRootYSeedPattern_sevenNonSkewSymmMatrix (d : Fin 4 → ℤ) :
    ¬ HasRealRootYSeedPattern sevenNonSkewSymmMatrix d := by
  intro hreal
  have hadm := hreal.isAdmissibleQuasiCartanCompanion []
  rw [matrixAtWord_nil] at hadm
  exact not_isAdmissibleQuasiCartanCompanion_sevenNonSkewSymmMatrix _ d hadm

/-- Sharpness (under standard Lean axioms) witness on `Fin 4`: there exists a genuinely
non-skew-symmetric
$d$-skew-symmetrizable exchange matrix with non-acyclic diagram that fails
`HasRealRootYSeedPattern` for every weight family `d' : Fin 4 → ℤ`. -/
theorem exists_nonSkewSymmetric_isSkewSymmetrizer_not_hasRealRootYSeedPattern :
    ∃ (B₀ : Matrix (Fin 4) (Fin 4) ℤ) (d : Fin 4 → ℤ),
      B₀.IsSkewSymmetrizer d ∧ ¬ B₀.IsSkewSymmetrizer (fun _ ↦ 1) ∧
        ¬ IsAcyclicDiagram B₀ ∧ ∀ d' : Fin 4 → ℤ, ¬ HasRealRootYSeedPattern B₀ d' :=
  ⟨sevenNonSkewSymmMatrix, ![1, 1, 2, 1], isSkewSymmetrizer_sevenNonSkewSymmMatrix,
    not_isSkewSymmetrizer_one_sevenNonSkewSymmMatrix,
    not_isAcyclicDiagram_sevenNonSkewSymmMatrix,
    not_hasRealRootYSeedPattern_sevenNonSkewSymmMatrix⟩

end NonSkewSymmObstruction

end TauCeti
