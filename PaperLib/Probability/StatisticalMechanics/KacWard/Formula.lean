module

public import PaperLib.Probability.StatisticalMechanics.KacWard.EvenSign

import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# The Kac–Ward Determinant Formula for Planar Graphs

Proves the **Kac–Ward determinant formula** (`SimpleGraph.det_one_sub_kacWardMatrix_eq_sq`):
for every finite simple graph `G` with a straight-line planar embedding `z : V → ℂ` and directed
edge weights `x : G.Dart → ℂ` with undirected product weights `xUndir d.edge = x d * x d.symm`,
$$\det(I - \Lambda_G(z, \vec{x})) = Z_G(x_{\mathrm{undir}})^2.$$

We first prove the general characteristic-free Pfaffian expansion for `symplecticBlockDiag m R + B`
over any commutative ring `R`, where `B` is any `2m × 2m` alternating matrix:
$$\mathrm{Pf}(J_m^{\mathrm{diag}} + B) = \sum_{S \subseteq \mathrm{Fin}\, m} \mathrm{Pf}(B|_{2S}).$$
Applying this to the conjugated alternating Kasteleyn–Kac–Ward matrix
`A = (kacWardSkewMatrix G z x).submatrix e e` indexed by `e = kacWardEdgeEquiv G hz G.edgeFinset`:
* `A = symplecticBlockDiag m ℂ + B`, where `B` is block-diagonal across vertices `v : V`.
* On any edge subset `ω ⊆ G.edgeFinset`, `B|_ω` has odd-dimensional vertex blocks (hence vanishing
  Pfaffian) whenever `ω ∉ G.evenSubgraphs`.
* On any even subgraph `ω ∈ G.evenSubgraphs`, reordering into vertex-grouped angle-sorted order
  gives `Pf(B|_ω) = kacWardSign G hz hω * ∏ e ∈ ω, xUndir e = ∏ e ∈ ω, xUndir e` via
  `SimpleGraph.kacWardSign_evenSubgraph_eq_one` and the strict-upper alternating Pfaffian formula
  `Pf(-S_{2r}) = (-1)^r`.

Squaring via Cayley's identity `Matrix.IsAlternating.pfaffian_sq_eq_det` and
`SimpleGraph.det_kacWardSkewMatrix_eq_det_one_sub_kacWardMatrix` yields the Kac–Ward formula,
the null-eigenvector characterization `Z_G(x) = 0 ↔ ∃ φ ≠ 0, Λ_G φ = φ`, and a concrete
`[Nontrivial]` verification on `K₃`.

## Main declarations

* `SimpleGraph.doubledOrderEmb`, `SimpleGraph.doubledOrderEmb_def`,
  `SimpleGraph.pfaffian_symplecticBlockDiag_add`: general Pfaffian expansion of
  `Matrix.symplecticBlockDiag m R + B` over any commutative ring `R` as a sum over subsets
  `S : Finset (Fin m)` of the principal sub-Pfaffians of `B` on the doubled index set.
* `SimpleGraph.pfaffian_kacWardSkewMatrix_eq_evenSubgraphPartition`: for any straight-line planar
  embedding `z` of a finite simple graph `G`, the Pfaffian of `kacWardSkewMatrix G z x` in the
  canonical edge-paired ordering `kacWardEdgeEquiv` equals `G.evenSubgraphPartition xUndir`.
* `SimpleGraph.det_one_sub_kacWardMatrix_eq_sq`: the **Kac–Ward determinant formula**
  `(1 - G.kacWardMatrix z x).det = (G.evenSubgraphPartition xUndir) ^ 2`.
* `SimpleGraph.evenSubgraphPartition_eq_zero_iff_exists_kacWardMatrix_fixed`: null-eigenvector
  criterion `G.evenSubgraphPartition xUndir = 0 ↔ ∃ φ ≠ 0, G.kacWardMatrix z x *ᵥ φ = φ`.
* `SimpleGraph.det_one_sub_kacWardMatrix_completeGraph_fin3`: concrete `[Nontrivial]` witness on
  `K₃` embedded at `0, 1, i`.
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### Section 1: Pfaffian expansion of `symplecticBlockDiag m R + B` -/

section SymplecticPfaffianExpansion

variable {R : Type*} [CommRing R]

/-- The strictly increasing embedding `Fin (2 * S.card) → Fin (2 * m)` pairing each element of
`S : Finset (Fin m)` (in increasing order) with its two indices `2k, 2k + 1`. -/
def doubledOrderEmb {m : ℕ} (S : Finset (Fin m)) : Fin (2 * S.card) → Fin (2 * m) :=
  fun i ↦
    let k := S.orderEmbOfFin rfl ⟨i.1 / 2, by omega⟩
    ⟨2 * k.1 + i.1 % 2, by have := k.2; omega⟩

/-- Definitional expansion of `SimpleGraph.doubledOrderEmb`. -/
theorem doubledOrderEmb_def {m : ℕ} (S : Finset (Fin m)) (i : Fin (2 * S.card)) :
    doubledOrderEmb S i =
      ⟨2 * (S.orderEmbOfFin rfl ⟨i.1 / 2, by omega⟩).1 + i.1 % 2, by
        have := (S.orderEmbOfFin rfl ⟨i.1 / 2, by omega⟩).2; omega⟩ := rfl

private lemma doubledOrderEmb_univ {m : ℕ} (i : Fin (2 * (Finset.univ : Finset (Fin m)).card)) :
    doubledOrderEmb (Finset.univ : Finset (Fin m)) i = Fin.cast (by simp) i := by
  have hcard : (Finset.univ : Finset (Fin m)).card = m := by simp
  have hord : ∀ k : Fin (Finset.univ : Finset (Fin m)).card,
      ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl k).1 = k.1 := by
    intro k
    have hsm1 : StrictMono (fun j : Fin (Finset.univ : Finset (Fin m)).card ↦
        (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl j) :=
      ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl).strictMono
    have hsm2 : StrictMono (fun j : Fin (Finset.univ : Finset (Fin m)).card ↦
        Fin.cast hcard j) := fun _ _ hab ↦ hab
    have hrange : Set.range (fun j : Fin (Finset.univ : Finset (Fin m)).card ↦
        (Finset.univ : Finset (Fin m)).orderEmbOfFin rfl j) =
        Set.range (fun j : Fin (Finset.univ : Finset (Fin m)).card ↦ Fin.cast hcard j) := by
      rw [Finset.range_orderEmbOfFin, Finset.coe_univ]
      ext x; simp only [Set.mem_univ, Set.mem_range, true_iff]
      exact ⟨Fin.cast hcard.symm x, Fin.ext rfl⟩
    have hfun := (StrictMono.range_inj_of_wellFoundedLT hsm1 hsm2).mp hrange
    exact congrArg Fin.val (congrFun hfun k)
  apply Fin.ext
  rw [doubledOrderEmb_def, Fin.val_cast]
  change 2 * ((Finset.univ : Finset (Fin m)).orderEmbOfFin rfl ⟨i.1 / 2, by omega⟩).1 +
      i.1 % 2 = i.1
  rw [hord]; dsimp only; omega

/-- Permutation congruence of the Pfaffian: reindexing a `2m × 2m` alternating matrix by a
permutation `σ` scales its Pfaffian by `Equiv.Perm.sign σ`. -/
private lemma pfaffian_submatrix_perm {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hM : M.IsAlternating) (σ : Equiv.Perm (Fin (2 * m))) :
    (hM.submatrix σ).pfaffian = (Equiv.Perm.sign σ : R) * hM.pfaffian := by
  let P : Matrix (Fin (2 * m)) (Fin (2 * m)) R := (σ⁻¹).permMatrix R
  have hcongr : M.submatrix σ σ = Pᵀ * M * P := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, P,
      Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
    rw [Finset.sum_eq_single (σ j)]
    · have hσj : σ⁻¹ (σ j) = j := Equiv.symm_apply_apply σ j
      simp only [hσj, Option.mem_def, Option.some.injEq, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro k _ hk
        have hne : σ.symm k ≠ i := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
        simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    · intro k _ hk
      have hne : σ.symm k ≠ j := fun h ↦ hk (by rw [← h, Equiv.apply_symm_apply])
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  have hdet : P.det = (Equiv.Perm.sign σ : R) := by
    rw [Matrix.det_permutation, Equiv.Perm.sign_inv]
  calc
    (hM.submatrix σ).pfaffian = (hM.congr P).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ congrFun (congrFun hcongr i) j
    _ = P.det * hM.pfaffian := hM.pfaffian_congr P
    _ = (Equiv.Perm.sign σ : R) * hM.pfaffian := by rw [hdet]

/-- Diagonal congruence of the Pfaffian: scaling row `i` and column `i` by `w i` scales the
Pfaffian by `∏ i, w i`. -/
private lemma pfaffian_diagonal_congr {m : ℕ} {M : Matrix (Fin (2 * m)) (Fin (2 * m)) R}
    (hM : M.IsAlternating) (w : Fin (2 * m) → R) :
    let N : Matrix (Fin (2 * m)) (Fin (2 * m)) R := fun i j ↦ w i * M i j * w j
    have hN : N.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
      ext i j; change N j i = -N i j; dsimp only [N]; rw [hM.apply_symm i j]; ring,
      fun i ↦ by dsimp only [N]; rw [hM.diag_eq_zero, mul_zero, zero_mul]⟩
    hN.pfaffian = (∏ i : Fin (2 * m), w i) * hM.pfaffian := by
  intro N hN
  have heq : N = (Matrix.diagonal w)ᵀ * M * Matrix.diagonal w := by
    ext i j; simp [N, Matrix.diagonal_transpose]
  calc
    hN.pfaffian = (hM.congr (Matrix.diagonal w)).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ congrFun (congrFun heq i) j
    _ = (Matrix.diagonal w).det * hM.pfaffian := hM.pfaffian_congr (Matrix.diagonal w)
    _ = (∏ i : Fin (2 * m), w i) * hM.pfaffian := by rw [Matrix.det_diagonal]

/-- Adding a single rank-2 alternating matrix `E_{0, 1}` shifts the Pfaffian by the Pfaffian of the
principal submatrix deleting indices `0` and `1`. -/
private lemma pfaffian_add_e01 {m : ℕ} {M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R}
    (hM : M.IsAlternating) :
    let E01 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
      fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0
    have hE01 : E01.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
      ext i j; change E01 j i = -E01 i j; dsimp only [E01]
      split_ifs <;> first | (exfalso; omega) | ring,
      fun i ↦ by dsimp only [E01]; split_ifs <;> first | rfl | omega⟩
    (hE01.add hM).pfaffian =
      (hM.submatrix (fun j : Fin (2 * m) ↦ ⟨j.1 + 2, by omega⟩)).pfaffian + hM.pfaffian := by
  intro E01 hE01
  rw [Matrix.IsAlternating.pfaffian_succ (hE01.add hM), Matrix.IsAlternating.pfaffian_succ hM,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  have hsub_eq : ∀ k : Fin (2 * m + 1),
      ((hE01.add hM).submatrix (fun j : Fin (2 * m) ↦
          Fin.cast (by omega) (k.succAbove j).succ)).pfaffian =
        (hM.submatrix (fun j : Fin (2 * m) ↦
          Fin.cast (by omega) (k.succAbove j).succ)).pfaffian := fun k ↦ by
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
    change E01 (Fin.cast (by omega) (k.succAbove a).succ)
        (Fin.cast (by omega) (k.succAbove b).succ) +
      M (Fin.cast (by omega) (k.succAbove a).succ)
        (Fin.cast (by omega) (k.succAbove b).succ) =
      M (Fin.cast (by omega) (k.succAbove a).succ)
        (Fin.cast (by omega) (k.succAbove b).succ)
    dsimp only [E01]
    have ha : (Fin.cast (show 2 * m + 1 + 1 = 2 * (m + 1) by omega)
        (k.succAbove a).succ).1 ≠ 0 := by simp
    have hb : (Fin.cast (show 2 * m + 1 + 1 = 2 * (m + 1) by omega)
        (k.succAbove b).succ).1 ≠ 0 := by simp
    rw [ite_eq_right (fun h ↦ ha h.1), ite_eq_right (fun h ↦ hb h.2), zero_add]
  have h0_entry : (E01 + M) 0 (Fin.cast (by omega) (0 : Fin (2 * m + 1)).succ) =
      1 + M 0 (Fin.cast (by omega) (0 : Fin (2 * m + 1)).succ) := by
    change E01 0 (Fin.cast (by omega) (0 : Fin (2 * m + 1)).succ) +
      M 0 (Fin.cast (by omega) (0 : Fin (2 * m + 1)).succ) = _
    dsimp only [E01]
    have h01 : ((0 : Fin (2 * (m + 1))) : ℕ) = 0 ∧
        (Fin.cast (show 2 * m + 1 + 1 = 2 * (m + 1) by omega) (0 : Fin (2 * m + 1)).succ).1 = 1 :=
      ⟨rfl, rfl⟩
    rw [ite_eq_left h01]
  have h0_sub :
      (hM.submatrix (fun j : Fin (2 * m) ↦
          Fin.cast (by omega) ((0 : Fin (2 * m + 1)).succAbove j).succ)).pfaffian =
        (hM.submatrix (fun j : Fin (2 * m) ↦ ⟨j.1 + 2, by omega⟩)).pfaffian := by
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
    simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
    rfl
  have hsucc_sum :
      (∑ r : Fin (2 * m),
        (-1 : R) ^ (r.succ : ℕ) * (E01 + M) 0 (Fin.cast (by omega) r.succ.succ) *
          ((hE01.add hM).submatrix (fun j : Fin (2 * m) ↦
            Fin.cast (by omega) (r.succ.succAbove j).succ)).pfaffian) =
      ∑ r : Fin (2 * m),
        (-1 : R) ^ (r.succ : ℕ) * M 0 (Fin.cast (by omega) r.succ.succ) *
          (hM.submatrix (fun j : Fin (2 * m) ↦
            Fin.cast (by omega) (r.succ.succAbove j).succ)).pfaffian := by
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hsub_eq r.succ]
    have hE0 : (E01 + M) 0 (Fin.cast (by omega) r.succ.succ) =
        M 0 (Fin.cast (by omega) r.succ.succ) := by
      change E01 0 (Fin.cast (by omega) r.succ.succ) + M 0 (Fin.cast (by omega) r.succ.succ) = _
      dsimp only [E01]
      have hne : (Fin.cast (show 2 * m + 1 + 1 = 2 * (m + 1) by omega) r.succ.succ).1 ≠ 1 := by
        simp [Fin.val_succ]
      have h0ne : ((0 : Fin (2 * (m + 1))) : ℕ) ≠ 1 := by simp
      rw [ite_eq_right (fun h ↦ hne h.2), ite_eq_right (fun h ↦ h0ne h.1), zero_add]
    rw [hE0]
  rw [hsub_eq 0, h0_entry, h0_sub, hsucc_sum]
  simp only [Fin.val_zero, pow_zero, one_mul]
  ring

/-- Moving pair `k : Fin (m + 1)` to position `0` (shifting pairs `0, …, k-1` right by one pair)
is an even permutation of `Fin (2 * (m + 1))`. -/
private def pairFrontPerm {m : ℕ} (k : Fin (m + 1)) : Equiv.Perm (Fin (2 * (m + 1))) :=
  let φ : Fin (2 * (m + 1)) ≃ Fin (m + 1) × Fin 2 :=
    (finCongr (Nat.mul_comm 2 (m + 1))).trans finProdFinEquiv.symm
  let τ : Equiv.Perm (Fin (m + 1)) :=
    { toFun := fun j ↦ if j = 0 then k else if j.1 ≤ k.1 then ⟨j.1 - 1, by omega⟩ else j
      invFun := fun j ↦ if j = k then 0 else if h : j.1 < k.1 then ⟨j.1 + 1, by omega⟩ else j
      left_inv := fun j ↦ by
        by_cases h0 : j = 0
        · subst h0; simp
        · by_cases hle : j.1 ≤ k.1
          · have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ h0 (Fin.ext h)
            have hne : (⟨j.1 - 1, by omega⟩ : Fin (m + 1)) ≠ k := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have hlt : j.1 - 1 < k.1 := by omega
            simp only [h0, ↓reduceIte, hle, hne, hlt, ↓reduceDIte]
            exact Fin.ext (show j.1 - 1 + 1 = j.1 by omega)
          · have hne : j ≠ k := fun h ↦ hle (by rw [h])
            have hnot : ¬ j.1 < k.1 := by omega
            simp [h0, hle, hne, hnot]
      right_inv := fun j ↦ by
        by_cases hk : j = k
        · subst hk; simp
        · by_cases hlt : j.1 < k.1
          · have hne0 : (⟨j.1 + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := fun h ↦ by
              have := congrArg Fin.val h; dsimp at this; omega
            have hle : j.1 + 1 ≤ k.1 := by omega
            simp only [hk, ↓reduceIte, hlt, ↓reduceDIte, hne0, hle]
            exact Fin.ext (show j.1 + 1 - 1 = j.1 by omega)
          · have hne0 : j ≠ 0 := fun h ↦ by
              have h0 : j.1 = 0 := congrArg Fin.val h
              exact hk (Fin.ext (by omega))
            have hnot : ¬ j.1 ≤ k.1 := fun hle ↦ hk (Fin.ext (by omega))
            simp [hk, hlt, hne0, hnot] }
  (φ.trans (Equiv.prodCongr τ (Equiv.refl (Fin 2)))).trans φ.symm

private lemma sign_pairFrontPerm {m : ℕ} (k : Fin (m + 1)) :
    Equiv.Perm.sign (pairFrontPerm k) = 1 := by
  dsimp only [pairFrontPerm]
  rw [Equiv.Perm.sign_trans_trans_symm]
  change Equiv.Perm.sign (Equiv.prodCongrLeft fun _ : Fin 2 ↦ _) = 1
  rw [Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two, ← sq, Int.units_sq]

/-- Adding a single symplectic block `E_{2k, 2k+1}` at any `k : Fin (m + 1)` to an alternating
matrix `M` shifts its Pfaffian by the Pfaffian of the principal submatrix deleting `2k, 2k+1`
(preserving the order of all other pairs). -/
private lemma pfaffian_add_block {m : ℕ} {M : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R}
    (hM : M.IsAlternating) (k : Fin (m + 1)) :
    let Ek : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
      fun i j ↦ if i.1 = 2 * k.1 ∧ j.1 = 2 * k.1 + 1 then 1
        else if i.1 = 2 * k.1 + 1 ∧ j.1 = 2 * k.1 then -1 else 0
    have hEk : Ek.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
      ext i j; change Ek j i = -Ek i j; dsimp only [Ek]
      split_ifs <;> first | (exfalso; omega) | ring,
      fun i ↦ by dsimp only [Ek]; split_ifs <;> first | rfl | omega⟩
    (hEk.add hM).pfaffian =
      (hM.submatrix (doubledOrderEmb (Finset.univ.erase k))).pfaffian + hM.pfaffian := by
  intro Ek hEk
  let σ := pairFrontPerm k
  have hσ_sign : Equiv.Perm.sign σ = 1 := sign_pairFrontPerm k
  have hσ_val : ∀ i : Fin (2 * (m + 1)),
      (σ i).1 =
        if i.1 / 2 = 0 then 2 * k.1 + i.1 % 2
        else if i.1 / 2 ≤ k.1 then 2 * (i.1 / 2 - 1) + i.1 % 2
        else i.1 := by
    intro i
    set q : Fin (m + 1) := ⟨i.1 / 2, by omega⟩
    set r : Fin 2 := ⟨i.1 % 2, by omega⟩
    have hφ : finProdFinEquiv.symm (finCongr (Nat.mul_comm 2 (m + 1)) i) = (q, r) := by
      have h1 : finProdFinEquiv (q, r) = finCongr (Nat.mul_comm 2 (m + 1)) i := by
        apply Fin.ext
        simp only [finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast]
        simp only [q, r]; omega
      rw [← h1, Equiv.symm_apply_apply]
    have hφ_symm : ∀ (a : Fin (m + 1)) (b : Fin 2),
        (((finCongr (Nat.mul_comm 2 (m + 1))).trans finProdFinEquiv.symm).symm (a, b)).1 =
          2 * a.1 + b.1 := fun a b ↦ by
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, finCongr_symm, finCongr_apply,
        Fin.val_cast, finProdFinEquiv, Equiv.coe_fn_mk]
      have := b.2; omega
    dsimp only [σ, pairFrontPerm, Equiv.trans_apply]
    rw [hφ, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_apply, hφ_symm]
    dsimp only [Equiv.coe_fn_mk]
    by_cases h0 : q = 0
    · have h0' : i.1 / 2 = 0 := congrArg Fin.val h0
      simp only [h0, h0', ↓reduceIte, r]
    · have h0' : i.1 / 2 ≠ 0 := fun h ↦ h0 (Fin.ext h)
      by_cases hle : q.1 ≤ k.1
      · simp only [h0, h0', hle, ↓reduceIte, q, r]
      · simp only [h0, h0', hle, ↓reduceIte, q, r]; omega
  have hreind1 : (hEk.add hM).pfaffian = ((hEk.add hM).submatrix σ).pfaffian := by
    rw [pfaffian_submatrix_perm (hEk.add hM) σ, hσ_sign]; simp
  have hreind2 : hM.pfaffian = (hM.submatrix σ).pfaffian := by
    rw [pfaffian_submatrix_perm hM σ, hσ_sign]; simp
  let E01 : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
    fun i j ↦ if i.1 = 0 ∧ j.1 = 1 then 1 else if i.1 = 1 ∧ j.1 = 0 then -1 else 0
  have hE01 : E01.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
    ext i j; change E01 j i = -E01 i j; dsimp only [E01]
    split_ifs <;> first | (exfalso; omega) | ring,
    fun i ↦ by dsimp only [E01]; split_ifs <;> first | rfl | omega⟩
  have hEk_sub : (Ek + M).submatrix σ σ = E01 + M.submatrix σ σ := by
    ext i j
    change Ek (σ i) (σ j) + M (σ i) (σ j) = E01 i j + M (σ i) (σ j)
    congr 1
    dsimp only [Ek, E01]
    rw [hσ_val i, hσ_val j]
    have hcond1 : ((if i.1 / 2 = 0 then 2 * k.1 + i.1 % 2
        else if i.1 / 2 ≤ k.1 then 2 * (i.1 / 2 - 1) + i.1 % 2 else i.1) = 2 * k.1) ↔ i.1 = 0 := by
      split_ifs <;> omega
    have hcond2 : ((if j.1 / 2 = 0 then 2 * k.1 + j.1 % 2
        else if j.1 / 2 ≤ k.1 then 2 * (j.1 / 2 - 1) + j.1 % 2 else j.1) = 2 * k.1 + 1) ↔
        j.1 = 1 := by
      split_ifs <;> omega
    have hcond3 : ((if i.1 / 2 = 0 then 2 * k.1 + i.1 % 2
        else if i.1 / 2 ≤ k.1 then 2 * (i.1 / 2 - 1) + i.1 % 2 else i.1) = 2 * k.1 + 1) ↔
        i.1 = 1 := by
      split_ifs <;> omega
    have hcond4 : ((if j.1 / 2 = 0 then 2 * k.1 + j.1 % 2
        else if j.1 / 2 ≤ k.1 then 2 * (j.1 / 2 - 1) + j.1 % 2 else j.1) = 2 * k.1) ↔ j.1 = 0 := by
      split_ifs <;> omega
    rw [if_congr (and_congr hcond1 hcond2) rfl (if_congr (and_congr hcond3 hcond4) rfl rfl)]
  have hpf_add : ((hEk.add hM).submatrix σ).pfaffian =
      ((hM.submatrix σ).submatrix (fun j : Fin (2 * m) ↦ ⟨j.1 + 2, by omega⟩)).pfaffian +
        (hM.submatrix σ).pfaffian := by
    have h1 : ((hEk.add hM).submatrix σ).pfaffian = (hE01.add (hM.submatrix σ)).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ congrFun (congrFun hEk_sub i) j
    rw [h1]
    exact pfaffian_add_e01 (hM.submatrix σ)
  have herase_card : (Finset.univ.erase k).card = m := by simp
  have hsub_match :
      ((hM.submatrix σ).submatrix (fun j : Fin (2 * m) ↦ ⟨j.1 + 2, by omega⟩)).pfaffian =
        (hM.submatrix (doubledOrderEmb (Finset.univ.erase k))).pfaffian := by
    refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ herase_card.symm fun a b ↦ ?_
    have hmap : ∀ j : Fin (2 * m),
        σ ⟨j.1 + 2, by omega⟩ =
          doubledOrderEmb (Finset.univ.erase k) (Fin.cast (by rw [herase_card]) j) := by
      intro j
      have hord : ∀ r : Fin (Finset.univ.erase k).card,
          (Finset.univ.erase k).orderEmbOfFin rfl r = k.succAbove (Fin.cast herase_card r) := by
        have hsm1 := ((Finset.univ.erase k).orderEmbOfFin rfl).strictMono
        have hsm2 : StrictMono (fun r : Fin (Finset.univ.erase k).card ↦
            k.succAbove (Fin.cast herase_card r)) :=
          k.strictMono_succAbove.comp fun _ _ h ↦ h
        have hrange : Set.range ((Finset.univ.erase k).orderEmbOfFin rfl) =
            Set.range (fun r : Fin (Finset.univ.erase k).card ↦
              k.succAbove (Fin.cast herase_card r)) := by
          rw [Finset.range_orderEmbOfFin]
          ext x; simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
            Set.mem_singleton_iff, true_and, Set.mem_range]
          refine ⟨fun hxk ↦ ?_, by rintro ⟨r, rfl⟩; exact Fin.succAbove_ne k _⟩
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hxk
          exact ⟨Fin.cast herase_card.symm r, by simpa using hr⟩
        exact fun r ↦ congrFun ((StrictMono.range_inj_of_wellFoundedLT hsm1 hsm2).mp hrange) r
      apply Fin.ext
      rw [hσ_val, doubledOrderEmb_def]
      change (if (j.1 + 2) / 2 = 0 then _ else if (j.1 + 2) / 2 ≤ k.1 then _ else _) =
        2 * ((Finset.univ.erase k).orderEmbOfFin rfl ⟨j.1 / 2, by omega⟩).1 + j.1 % 2
      rw [hord]
      have hsa : (k.succAbove (Fin.cast herase_card ⟨j.1 / 2, by omega⟩)).1 =
          if j.1 / 2 < k.1 then j.1 / 2 else j.1 / 2 + 1 := by
        simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_cast]
        split_ifs <;> simp
      rw [hsa]
      change (if (j.1 + 2) / 2 = 0 then 2 * k.1 + (j.1 + 2) % 2
        else if (j.1 + 2) / 2 ≤ k.1 then 2 * ((j.1 + 2) / 2 - 1) + (j.1 + 2) % 2
        else j.1 + 2) = 2 * (if j.1 / 2 < k.1 then j.1 / 2 else j.1 / 2 + 1) + j.1 % 2
      split_ifs <;> omega
    simp only [Matrix.submatrix_apply, hmap]
  rw [hreind1, hpf_add, hsub_match, ← hreind2]

/-- Masked symplectic block-diagonal matrix: places `[0, 1; -1, 0]` on `2 × 2` blocks `k ∈ M` and
`0` on all blocks `k ∉ M`. -/
private def symplecticMask (m : ℕ) (R : Type*) [AddGroupWithOne R] (M : Finset (Fin m)) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  fun i j ↦ if ⟨i.1 / 2, by omega⟩ ∈ M then Matrix.symplecticBlockDiag m R i j else 0

private lemma isAlternating_symplecticMask (m : ℕ) (R : Type*) [AddGroupWithOne R]
    (M : Finset (Fin m)) : (symplecticMask m R M).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ by
    simp only [symplecticMask]; split_ifs
    · exact (Matrix.isAlternating_symplecticBlockDiag m R).diag_eq_zero i
    · rfl⟩
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, symplecticMask,
    Matrix.symplecticBlockDiag_apply]
  by_cases hdiv : i.1 / 2 = j.1 / 2
  · have hidx : (⟨j.1 / 2, by omega⟩ : Fin m) = ⟨i.1 / 2, by omega⟩ := Fin.ext hdiv.symm
    rw [hidx]
    by_cases hM : (⟨i.1 / 2, by omega⟩ : Fin m) ∈ M
    · rw [ite_eq_left hM, ite_eq_left hM, ite_eq_left hdiv.symm, ite_eq_left hdiv]
      split_ifs <;>
        first | (exfalso; omega) | exact neg_zero.symm | exact (neg_neg _).symm | rfl
    · rw [ite_eq_right hM, ite_eq_right hM, neg_zero]
  · have hdiv' : j.1 / 2 ≠ i.1 / 2 := Ne.symm hdiv
    rw [ite_eq_right hdiv', ite_eq_right hdiv, ite_self, ite_self]
    exact (neg_zero (G := R)).symm

/-- General masked Pfaffian expansion: for any mask `M : Finset (Fin m)` and any `2m × 2m`
alternating matrix `B`,
`Pf(symplecticMask m R M + B) = ∑ S ∈ M.powerset, Pf(B|_{2(Sᶜ)})`. -/
private lemma pfaffian_symplecticMask_add {m : ℕ} (M : Finset (Fin m))
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hB : B.IsAlternating) :
    ((isAlternating_symplecticMask m R M).add hB).pfaffian =
      ∑ S ∈ M.powerset, (hB.submatrix (doubledOrderEmb Sᶜ)).pfaffian := by
  generalize hk_card : M.card = c
  induction c generalizing m with
  | zero =>
    have hM0 : M = ∅ := Finset.card_eq_zero.mp hk_card
    subst hM0
    simp only [Finset.powerset_empty, Finset.sum_singleton]
    have hL : ((isAlternating_symplecticMask m R ∅).add hB).pfaffian = hB.pfaffian := by
      refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ ?_
      simp [symplecticMask]
    have hR : (hB.submatrix (doubledOrderEmb (∅ : Finset (Fin m))ᶜ)).pfaffian = hB.pfaffian := by
      have hcard_c : (∅ : Finset (Fin m))ᶜ.card = m := by simp
      refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ hcard_c fun i j ↦ ?_
      have hmap : ∀ a : Fin (2 * (∅ : Finset (Fin m))ᶜ.card),
          doubledOrderEmb (∅ : Finset (Fin m))ᶜ a = Fin.cast (by omega) a := fun a ↦ by
        have hstep : ∀ (U : Finset (Fin m)) (hU : U = Finset.univ) (x : Fin (2 * U.card)),
            doubledOrderEmb U x = Fin.cast (by rw [hU]; simp) x := by
          rintro _ rfl x; exact doubledOrderEmb_univ x
        exact (hstep (∅ : Finset (Fin m))ᶜ Finset.compl_empty a).trans (Fin.ext rfl)
      simp only [Matrix.submatrix_apply, hmap]
    rw [hL, hR]
  | succ c ih =>
    cases m with
    | zero =>
      have : M = ∅ := Finset.eq_empty_of_isEmpty M
      rw [this, Finset.card_empty] at hk_card; omega
    | succ m =>
      obtain ⟨k, hkM⟩ := Finset.card_pos.mp (by omega : 0 < M.card)
      set M' : Finset (Fin (m + 1)) := M.erase k
      have hM'_card : M'.card = c := by rw [Finset.card_erase_of_mem hkM, hk_card]; omega
      let Ek : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R :=
        fun i j ↦ if i.1 = 2 * k.1 ∧ j.1 = 2 * k.1 + 1 then 1
          else if i.1 = 2 * k.1 + 1 ∧ j.1 = 2 * k.1 then -1 else 0
      have hEk : Ek.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
        ext i j; change Ek j i = -Ek i j; dsimp only [Ek]
        split_ifs <;> first | (exfalso; omega) | ring,
        fun i ↦ by dsimp only [Ek]; split_ifs <;> first | rfl | omega⟩
      have hsplit : symplecticMask (m + 1) R M + B = Ek + (symplecticMask (m + 1) R M' + B) := by
        ext i j
        change symplecticMask (m + 1) R M i j + B i j =
          Ek i j + (symplecticMask (m + 1) R M' i j + B i j)
        rw [← add_assoc]
        congr 1
        dsimp only [symplecticMask, Ek, M']
        rw [Matrix.symplecticBlockDiag_apply]
        by_cases hki : (⟨i.1 / 2, by omega⟩ : Fin (m + 1)) = k
        · have hi_div : i.1 / 2 = k.1 := congrArg Fin.val hki
          rw [ite_eq_left (hki ▸ hkM),
            ite_eq_right (fun h ↦ (Finset.mem_erase.mp h).1 hki), add_zero]
          by_cases hdiv : i.1 / 2 = j.1 / 2
          · have hj_div : j.1 / 2 = k.1 := by omega
            rw [ite_eq_left hdiv]
            have h1 : (i.1 % 2 = 0 ∧ j.1 % 2 = 1) ↔ (i.1 = 2 * k.1 ∧ j.1 = 2 * k.1 + 1) := by omega
            have h2 : (i.1 % 2 = 1 ∧ j.1 % 2 = 0) ↔ (i.1 = 2 * k.1 + 1 ∧ j.1 = 2 * k.1) := by omega
            rw [if_congr h1 rfl (if_congr h2 rfl rfl)]
          · rw [ite_eq_right hdiv, ite_eq_right (by omega), ite_eq_right (by omega)]
        · have hi_div : i.1 / 2 ≠ k.1 := fun h ↦ hki (Fin.ext h)
          have hne1 : ¬ (i.1 = 2 * k.1 ∧ j.1 = 2 * k.1 + 1) := by omega
          have hne2 : ¬ (i.1 = 2 * k.1 + 1 ∧ j.1 = 2 * k.1) := by omega
          have hEk0 : (if i.1 = 2 * k.1 ∧ j.1 = 2 * k.1 + 1 then (1 : R)
              else if i.1 = 2 * k.1 + 1 ∧ j.1 = 2 * k.1 then -1 else 0) = 0 := by
            rw [ite_eq_right hne1, ite_eq_right hne2]
          rw [hEk0, zero_add]
          exact if_congr (by simp [Finset.mem_erase, hki]) rfl rfl
      have hstep : ((isAlternating_symplecticMask (m + 1) R M).add hB).pfaffian =
          (((isAlternating_symplecticMask (m + 1) R M').add hB).submatrix
              (doubledOrderEmb (Finset.univ.erase k))).pfaffian +
            ((isAlternating_symplecticMask (m + 1) R M').add hB).pfaffian := by
        have h1 : ((isAlternating_symplecticMask (m + 1) R M).add hB).pfaffian =
            (hEk.add ((isAlternating_symplecticMask (m + 1) R M').add hB)).pfaffian :=
          Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ congrFun (congrFun hsplit i) j
        rw [h1]
        exact pfaffian_add_block ((isAlternating_symplecticMask (m + 1) R M').add hB) k
      rw [hstep]
      have hTerm2 :
          ((isAlternating_symplecticMask (m + 1) R M').add hB).pfaffian =
            ∑ S ∈ M'.powerset, (hB.submatrix (doubledOrderEmb Sᶜ)).pfaffian :=
        ih M' hB hM'_card
      let M'_pre : Finset (Fin m) := M'.preimage k.succAbove k.succAbove_right_injective.injOn
      have hM'_pre_card : M'_pre.card = c := by
        have himg : M'_pre.image k.succAbove = M' := by
          ext x; simp only [Finset.mem_image, M'_pre, Finset.mem_preimage]
          refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hx).1
          exact ⟨a, hx, rfl⟩
        rw [← hM'_card, ← himg, Finset.card_image_of_injective _ k.succAbove_right_injective]
      have herase_card : (Finset.univ.erase k).card = m := by simp
      have hord_erase : ∀ r : Fin (Finset.univ.erase k).card,
          (Finset.univ.erase k).orderEmbOfFin rfl r = k.succAbove (Fin.cast herase_card r) := by
        have hsm1 := ((Finset.univ.erase k).orderEmbOfFin rfl).strictMono
        have hsm2 : StrictMono (fun r : Fin (Finset.univ.erase k).card ↦
            k.succAbove (Fin.cast herase_card r)) :=
          k.strictMono_succAbove.comp fun _ _ h ↦ h
        have hrange : Set.range ((Finset.univ.erase k).orderEmbOfFin rfl) =
            Set.range (fun r : Fin (Finset.univ.erase k).card ↦
              k.succAbove (Fin.cast herase_card r)) := by
          rw [Finset.range_orderEmbOfFin]
          ext x; simp only [Finset.coe_erase, Finset.coe_univ, Set.mem_sdiff, Set.mem_univ,
            Set.mem_singleton_iff, true_and, Set.mem_range]
          refine ⟨fun hxk ↦ ?_, by rintro ⟨r, rfl⟩; exact Fin.succAbove_ne k _⟩
          obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hxk
          exact ⟨Fin.cast herase_card.symm r, by simpa using hr⟩
        exact fun r ↦ congrFun ((StrictMono.range_inj_of_wellFoundedLT hsm1 hsm2).mp hrange) r
      let embK : Fin (2 * m) → Fin (2 * (m + 1)) :=
        fun j ↦ doubledOrderEmb (Finset.univ.erase k) (Fin.cast (by rw [herase_card]) j)
      have hembK_val : ∀ j : Fin (2 * m),
          (embK j).1 = 2 * (k.succAbove ⟨j.1 / 2, by omega⟩).1 + j.1 % 2 := fun j ↦ by
        simp only [embK, doubledOrderEmb_def, Fin.val_cast, hord_erase]
        rfl
      let Bsub : Matrix (Fin (2 * m)) (Fin (2 * m)) R := B.submatrix embK embK
      have hBsub : Bsub.IsAlternating := hB.submatrix embK
      have hTerm1_eq :
          (((isAlternating_symplecticMask (m + 1) R M').add hB).submatrix
              (doubledOrderEmb (Finset.univ.erase k))).pfaffian =
            ((isAlternating_symplecticMask m R M'_pre).add hBsub).pfaffian := by
        refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ herase_card fun a b ↦ ?_
        have hca : doubledOrderEmb (Finset.univ.erase k) a =
            embK (Fin.cast (by rw [herase_card]) a) := by
          simp only [embK, Fin.cast_cast, Fin.cast_eq_self]
        have hcb : doubledOrderEmb (Finset.univ.erase k) b =
            embK (Fin.cast (by rw [herase_card]) b) := by
          simp only [embK, Fin.cast_cast, Fin.cast_eq_self]
        simp only [Matrix.submatrix_apply, Matrix.add_apply, hca, hcb, Bsub]
        congr 1
        simp only [symplecticMask, Matrix.symplecticBlockDiag_apply, hembK_val, Fin.val_cast]
        have hdiv_a : (2 * (k.succAbove ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2 =
            (k.succAbove ⟨a.1 / 2, by omega⟩).1 := by omega
        have hdiv_b : (2 * (k.succAbove ⟨b.1 / 2, by omega⟩).1 + b.1 % 2) / 2 =
            (k.succAbove ⟨b.1 / 2, by omega⟩).1 := by omega
        have hmod_a : (2 * (k.succAbove ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) % 2 = a.1 % 2 := by omega
        have hmod_b : (2 * (k.succAbove ⟨b.1 / 2, by omega⟩).1 + b.1 % 2) % 2 = b.1 % 2 := by omega
        have hmem_iff :
            (⟨(2 * (k.succAbove ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2, by omega⟩ :
                Fin (m + 1)) ∈ M' ↔
            (⟨a.1 / 2, by omega⟩ : Fin m) ∈ M'_pre := by
          have hfin : (⟨(2 * (k.succAbove ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2, by omega⟩ :
              Fin (m + 1)) = k.succAbove ⟨a.1 / 2, by omega⟩ := Fin.ext hdiv_a
          rw [hfin]; simp [M'_pre]
        have hdiv_eq :
            (2 * (k.succAbove ⟨a.1 / 2, by omega⟩).1 + a.1 % 2) / 2 =
              (2 * (k.succAbove ⟨b.1 / 2, by omega⟩).1 + b.1 % 2) / 2 ↔ a.1 / 2 = b.1 / 2 := by
          rw [hdiv_a, hdiv_b]
          exact ⟨fun h ↦ congrArg Fin.val (k.succAbove_right_injective (Fin.ext h)),
            fun h ↦ congrArg (fun t ↦ (k.succAbove t).1) (Fin.ext h)⟩
        simp only [hmem_iff, hdiv_eq, hmod_a, hmod_b]
      rw [hTerm1_eq, ih M'_pre hBsub hM'_pre_card, hTerm2]
      have hM_ins : M = insert k M' := (Finset.insert_erase hkM).symm
      have hk_not_M' : k ∉ M' := Finset.notMem_erase k M
      rw [hM_ins, Finset.powerset_insert, Finset.sum_union]
      swap
      · rw [Finset.disjoint_left]
        intro S hS1 hS2
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
        exact hk_not_M' (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self k T))
      rw [add_comm, Finset.sum_image (fun A hA B hB h ↦ by
        have hA' : k ∉ A := fun hkA ↦ hk_not_M' (Finset.mem_powerset.mp hA hkA)
        have hB' : k ∉ B := fun hkB ↦ hk_not_M' (Finset.mem_powerset.mp hB hkB)
        simpa [Finset.erase_insert hA', Finset.erase_insert hB'] using
          congrArg (Finset.erase · k) h)]
      congr 1
      refine Finset.sum_bij (fun T _ ↦ T.image k.succAbove) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_powerset] at hT ⊢
        intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_preimage.mp (hT ha)
      · intro T₁ _ T₂ _ h; exact Finset.image_injective k.succAbove_right_injective h
      · intro S hS
        have hSsub : S ⊆ M' := Finset.mem_powerset.mp hS
        refine ⟨S.preimage k.succAbove k.succAbove_right_injective.injOn, ?_, ?_⟩
        · rw [Finset.mem_powerset]; intro a ha
          exact Finset.mem_preimage.mpr (hSsub (Finset.mem_preimage.mp ha))
        · ext x; simp only [Finset.mem_image, Finset.mem_preimage]
          refine ⟨by rintro ⟨a, ha, rfl⟩; exact ha, fun hx ↦ ?_⟩
          obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp (hSsub hx)).1
          exact ⟨a, hx, rfl⟩
      · intro T _
        have hcompl : (insert k (T.image k.succAbove))ᶜ = Tᶜ.image k.succAbove := by
          ext x
          simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_image, not_or]
          constructor
          · rintro ⟨hxk, hnot⟩
            obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hxk
            exact ⟨a, fun ha ↦ hnot ⟨a, ha, rfl⟩, rfl⟩
          · rintro ⟨a, ha, rfl⟩
            exact ⟨Fin.succAbove_ne k a,
              fun ⟨b, hb, hba⟩ ↦ ha (k.succAbove_right_injective hba ▸ hb)⟩
        have hcard_c : Tᶜ.card = (insert k (T.image k.succAbove))ᶜ.card := by
          rw [hcompl, Finset.card_image_of_injective _ k.succAbove_right_injective]
        refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ hcard_c fun a b ↦ ?_
        have hcomp : ∀ j : Fin (2 * Tᶜ.card),
            embK (doubledOrderEmb Tᶜ j) =
              doubledOrderEmb (insert k (T.image k.succAbove))ᶜ (Fin.cast (by rw [hcard_c]) j) := by
          intro j
          have hord : ∀ r : Fin Tᶜ.card,
              k.succAbove (Tᶜ.orderEmbOfFin rfl r) =
                (insert k (T.image k.succAbove))ᶜ.orderEmbOfFin rfl (Fin.cast hcard_c r) := by
            have hsm1 : StrictMono (fun r : Fin Tᶜ.card ↦ k.succAbove (Tᶜ.orderEmbOfFin rfl r)) :=
              k.strictMono_succAbove.comp (Tᶜ.orderEmbOfFin rfl).strictMono
            have hsm2 : StrictMono (fun r : Fin Tᶜ.card ↦
                (insert k (T.image k.succAbove))ᶜ.orderEmbOfFin rfl (Fin.cast hcard_c r)) :=
              ((insert k (T.image k.succAbove))ᶜ.orderEmbOfFin rfl).strictMono.comp fun _ _ h ↦ h
            have hrange :
                Set.range (fun r : Fin Tᶜ.card ↦ k.succAbove (Tᶜ.orderEmbOfFin rfl r)) =
                Set.range (fun r : Fin Tᶜ.card ↦
                  (insert k (T.image k.succAbove))ᶜ.orderEmbOfFin rfl (Fin.cast hcard_c r)) := by
              have hr1 : Set.range (fun r : Fin Tᶜ.card ↦ k.succAbove (Tᶜ.orderEmbOfFin rfl r)) =
                  ((Tᶜ.image k.succAbove : Finset (Fin (m + 1))) : Set (Fin (m + 1))) := by
                change Set.range (k.succAbove ∘ Tᶜ.orderEmbOfFin rfl) = _
                rw [Set.range_comp, Finset.range_orderEmbOfFin]; simp
              have hr2 : Set.range (fun r : Fin Tᶜ.card ↦
                  (insert k (T.image k.succAbove))ᶜ.orderEmbOfFin rfl (Fin.cast hcard_c r)) =
                  (((insert k (T.image k.succAbove))ᶜ : Finset (Fin (m + 1))) :
                    Set (Fin (m + 1))) := by
                ext x; simp only [Set.mem_range]
                constructor
                · rintro ⟨r, rfl⟩
                  exact Finset.mem_coe.mpr (Finset.orderEmbOfFin_mem _ rfl _)
                · intro hx
                  have hx' : x ∈ Set.range
                      ((insert k (T.image k.succAbove))ᶜ.orderEmbOfFin rfl) := by
                    rw [Finset.range_orderEmbOfFin]; exact hx
                  obtain ⟨r, hr⟩ := Set.mem_range.mp hx'
                  exact ⟨Fin.cast hcard_c.symm r, by simpa using hr⟩
              rw [hr1, hr2, hcompl]
            exact fun r ↦ congrFun ((StrictMono.range_inj_of_wellFoundedLT hsm1 hsm2).mp hrange) r
          apply Fin.ext
          rw [hembK_val, doubledOrderEmb_def, doubledOrderEmb_def]
          have hdiv : (2 * (Tᶜ.orderEmbOfFin rfl ⟨j.1 / 2, by omega⟩).1 + j.1 % 2) / 2 =
              (Tᶜ.orderEmbOfFin rfl ⟨j.1 / 2, by omega⟩).1 := by omega
          have hmod : (2 * (Tᶜ.orderEmbOfFin rfl ⟨j.1 / 2, by omega⟩).1 + j.1 % 2) % 2 =
              j.1 % 2 := by omega
          have hfin : (⟨(2 * (Tᶜ.orderEmbOfFin rfl ⟨j.1 / 2, by omega⟩).1 + j.1 % 2) / 2,
              by omega⟩ : Fin m) = Tᶜ.orderEmbOfFin rfl ⟨j.1 / 2, by omega⟩ := Fin.ext hdiv
          simp only [Fin.val_cast, hfin, hmod, hord]
          rfl
        simp only [Matrix.submatrix_apply, Bsub, hcomp]

/-- **Pfaffian expansion of `symplecticBlockDiag m R + B`**: over any commutative ring `R`, for any
`2m × 2m` alternating matrix `B`, the Pfaffian of `symplecticBlockDiag m R + B` equals the sum over
all subsets `S : Finset (Fin m)` of the Pfaffian of the principal submatrix `B` restricted to
`doubledOrderEmb S`. -/
theorem pfaffian_symplecticBlockDiag_add {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hB : B.IsAlternating) :
    ((Matrix.isAlternating_symplecticBlockDiag m R).add hB).pfaffian =
      ∑ S : Finset (Fin m), (hB.submatrix (doubledOrderEmb S)).pfaffian := by
  have hmask : Matrix.symplecticBlockDiag m R = symplecticMask m R Finset.univ := by
    ext i j; simp [symplecticMask]
  have h1 : ((Matrix.isAlternating_symplecticBlockDiag m R).add hB).pfaffian =
      ((isAlternating_symplecticMask m R Finset.univ).add hB).pfaffian :=
    Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ by simp [hmask]
  rw [h1, pfaffian_symplecticMask_add Finset.univ hB, Finset.powerset_univ]
  exact Equiv.sum_comp
    ({ toFun := Compl.compl, invFun := Compl.compl,
       left_inv := compl_compl, right_inv := compl_compl } : Finset (Fin m) ≃ Finset (Fin m))
    (fun S : Finset (Fin m) ↦ (hB.submatrix (doubledOrderEmb S)).pfaffian)

/-- The `2r × 2r` strict-upper `-1` alternating matrix `strictUpperNegSign r R₀`, with entry `-1`
for `i < j`, `+1` for `j < i`, and `0` on the diagonal. -/
private def strictUpperNegSign (r : ℕ) (R₀ : Type*) [Ring R₀] :
    Matrix (Fin (2 * r)) (Fin (2 * r)) R₀ :=
  fun i j ↦ if i < j then -1 else if j < i then 1 else 0

private lemma isAlternating_strictUpperNegSign (r : ℕ) (R₀ : Type*) [Ring R₀] :
    (strictUpperNegSign r R₀).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun i ↦ by simp [strictUpperNegSign]⟩
  ext i j
  change strictUpperNegSign r R₀ j i = -strictUpperNegSign r R₀ i j
  dsimp only [strictUpperNegSign]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h, ite_eq_left h, neg_neg]
  · simp
  · rw [ite_eq_left h, ite_eq_right h.not_gt, ite_eq_left h]

/-- The Pfaffian of the `2r × 2r` strict-upper `-1` alternating matrix equals `(-1) ^ r`. -/
private lemma pfaffian_strictUpperNegSign (r : ℕ) (R₀ : Type*) [CommRing R₀] :
    (isAlternating_strictUpperNegSign r R₀).pfaffian = (-1 : R₀) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Matrix.IsAlternating.pfaffian_succ]
    have hsub : ∀ k : Fin (2 * r + 1),
        ((isAlternating_strictUpperNegSign (r + 1) R₀).submatrix
          (fun j : Fin (2 * r) ↦ Fin.cast (by omega) (k.succAbove j).succ)).pfaffian =
          (-1 : R₀) ^ r := fun k ↦ by
      rw [← ih]
      refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun a b ↦ ?_
      change strictUpperNegSign (r + 1) R₀ _ _ = strictUpperNegSign r R₀ a b
      dsimp only [strictUpperNegSign]
      have hlt : ∀ x y : Fin (2 * r),
          (Fin.cast (show 2 * r + 1 + 1 = 2 * (r + 1) by omega) (k.succAbove x).succ <
            Fin.cast (show 2 * r + 1 + 1 = 2 * (r + 1) by omega) (k.succAbove y).succ) ↔ x < y :=
        fun x y ↦ by
          simp only [Fin.lt_def, Fin.val_cast, Fin.val_succ]
          exact Nat.succ_lt_succ_iff.trans (k.strictMono_succAbove.lt_iff_lt)
      simp only [hlt]
    have h0 : ∀ k : Fin (2 * r + 1),
        strictUpperNegSign (r + 1) R₀ 0 (Fin.cast (by omega) k.succ) = -1 := fun k ↦ by
      simp only [strictUpperNegSign]
      exact ite_eq_left (Fin.lt_def.mpr (by simp [Fin.val_succ]))
    simp_rw [hsub, h0]
    have hsum : (∑ k : Fin (2 * r + 1), (-1 : R₀) ^ (k : ℕ)) = 1 := by
      clear ih hsub h0
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [Fin.sum_univ_castSucc (n := 2 * (r + 1))]
        have hstep1 : (∑ i : Fin (2 * (r + 1)), (-1 : R₀) ^ (i.castSucc : ℕ)) =
            ∑ i : Fin (2 * r + 1 + 1), (-1 : R₀) ^ (i : ℕ) :=
          Finset.sum_bij (fun i _ ↦ Fin.cast (by omega) i) (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ h ↦ Fin.cast_injective _ h)
            (fun j _ ↦ ⟨Fin.cast (by omega) j, Finset.mem_univ _, by simp⟩) (fun _ _ ↦ by simp)
        rw [hstep1, Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ihr]
        have h1 : (-1 : R₀) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        have h2 : (-1 : R₀) ^ (2 * (r + 1)) = 1 := by rw [pow_mul]; norm_num
        rw [h1, h2]; ring
    calc
      (∑ k : Fin (2 * r + 1), (-1 : R₀) ^ (k : ℕ) * (-1 : R₀) * (-1 : R₀) ^ r)
          = (∑ k : Fin (2 * r + 1), (-1 : R₀) ^ (k : ℕ)) * ((-1 : R₀) * (-1 : R₀) ^ r) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 1 * ((-1 : R₀) * (-1 : R₀) ^ r) := by rw [hsum]
      _ = (-1 : R₀) ^ (r + 1) := by rw [one_mul, pow_succ']

/-- If an alternating `2m × 2m` matrix `M` over `ℂ` is block-diagonal with respect to a partition
`f : Fin (2 * m) → α`, and some fiber `{i | f i = a}` has odd cardinality, then `M.pfaffian = 0`. -/
private lemma pfaffian_eq_zero_of_odd_block {α : Type*} [DecidableEq α] {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hM : M.IsAlternating)
    (f : Fin (2 * m) → α) (hblock : ∀ i j, f i ≠ f j → M i j = 0)
    {a : α} (hodd : Odd (Finset.univ.filter fun i ↦ f i = a).card) :
    hM.pfaffian = 0 := by
  suffices hdet : M.det = 0 by
    exact sq_eq_zero_iff.mp (hM.pfaffian_sq_eq_det.trans hdet)
  set S : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ f i = a
  let e : Fin (2 * m) ≃ {i : Fin (2 * m) // i ∈ S} ⊕ {i : Fin (2 * m) // i ∉ S} :=
    (Equiv.sumCompl (· ∈ S)).symm
  have hreind : Matrix.reindex e e M =
      Matrix.fromBlocks (M.submatrix Subtype.val Subtype.val) 0 0
        (M.submatrix Subtype.val Subtype.val) := by
    ext x y
    rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases y with ⟨j, hj⟩ | ⟨j, hj⟩
    · simp [e]
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, e, Equiv.symm_symm, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      have hfi : f i = a := (Finset.mem_filter.mp hi).2
      have hfj : f j ≠ a := fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact hblock i j (hfi.symm ▸ hfj.symm)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, e, Equiv.symm_symm, Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
      have hfi : f i ≠ a := fun h ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hfj : f j = a := (Finset.mem_filter.mp hj).2
      exact hblock i j (hfj.symm ▸ hfi)
    · simp [e]
  have hodd_card : Odd (Fintype.card {i : Fin (2 * m) // i ∈ S}) := by rwa [Fintype.card_coe]
  have hdet_S : (M.submatrix (Subtype.val : {i : Fin (2 * m) // i ∈ S} → Fin (2 * m))
      Subtype.val).det = 0 :=
    (hM.submatrix Subtype.val).det_eq_zero_of_odd hodd_card
  rw [← Matrix.det_reindex_self e M, hreind, Matrix.det_fromBlocks_zero₂₁, hdet_S, zero_mul]

/-- The Pfaffian of an alternating `2m × 2m` block-diagonal matrix whose blocks are contiguous
even-sized `strictUpperNegSign` matrices equals `(-1) ^ m`. -/
private lemma pfaffian_contiguous_strictUpperNegSign {m : ℕ}
    {M : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ} (hM : M.IsAlternating)
    (f : Fin (2 * m) → ℕ) (hmono : Monotone f)
    (heven : ∀ k : ℕ, Even (Finset.univ.filter fun i ↦ f i = k).card)
    (hval : ∀ i j : Fin (2 * m), M i j =
      if f i = f j then (if i < j then -1 else if j < i then 1 else 0) else 0) :
    hM.pfaffian = (-1 : ℂ) ^ m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · set k0 : ℕ := f ⟨0, by omega⟩
      set S0 : Finset (Fin (2 * m)) := Finset.univ.filter fun i ↦ f i = k0
      have h0_mem : (⟨0, by omega⟩ : Fin (2 * m)) ∈ S0 := by simp [S0, k0]
      obtain ⟨r, hr_card⟩ := heven k0
      have h2r : S0.card = 2 * r := by
        change (Finset.univ.filter fun i ↦ f i = k0).card = 2 * r; omega
      have hr_pos : 0 < r := by
        have hpos : 0 < S0.card := Finset.card_pos.mpr ⟨_, h0_mem⟩; omega
      have hr_le : r ≤ m := by
        have hle : S0.card ≤ (Finset.univ : Finset (Fin (2 * m))).card := Finset.card_le_univ _
        rw [Finset.card_univ, Fintype.card_fin] at hle; omega
      have hS0_iff : ∀ i : Fin (2 * m), f i = k0 ↔ i.1 < 2 * r := by
        have hinit : ∀ i j : Fin (2 * m), j ∈ S0 → i ≤ j → i ∈ S0 := fun i j hj hij ↦ by
          have hj_eq : f j = k0 := (Finset.mem_filter.mp hj).2
          have h1 : k0 ≤ f i := hmono (Fin.le_def.mpr (Nat.zero_le _))
          have h2 : f i ≤ f j := hmono hij
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        set I0 : Finset (Fin (2 * m)) := Finset.univ.filter fun i : Fin (2 * m) ↦ i.1 < 2 * r
        have hI0_card : I0.card = 2 * r := by
          have hbij : I0.card = (Finset.univ : Finset (Fin (2 * r))).card := by
            symm
            refine Finset.card_bij (fun (a : Fin (2 * r)) _ ↦ (⟨a.1, by omega⟩ : Fin (2 * m)))
              ?_ ?_ ?_
            · intro a _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
            · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
            · intro j hj
              exact ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
          simpa using hbij
        have hsub : S0 ⊆ I0 ∨ I0 ⊆ S0 := by
          by_cases h1 : S0 ⊆ I0
          · exact Or.inl h1
          · right
            obtain ⟨j, hjS, hjI⟩ := Finset.not_subset.mp h1
            have hj_ge : 2 * r ≤ j.1 := by
              have : ¬ j.1 < 2 * r := fun hlt ↦ hjI (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
              omega
            intro i hi
            have hi_lt : i.1 < 2 * r := (Finset.mem_filter.mp hi).2
            exact hinit i j hjS (Fin.le_def.mpr (by omega))
        have hS0_eq : S0 = I0 := by
          rcases hsub with h | h
          · exact Finset.eq_of_subset_of_card_le h (by omega)
          · exact (Finset.eq_of_subset_of_card_le h (by omega)).symm
        intro i
        have := Finset.ext_iff.mp hS0_eq i
        simpa [S0, I0] using this
      set m' : ℕ := m - r
      have hm_eq : m = r + m' := by omega
      let Mrest : Matrix (Fin (2 * m')) (Fin (2 * m')) ℂ :=
        M.submatrix (fun i : Fin (2 * m') ↦ ⟨2 * r + i.1, by omega⟩)
          (fun i : Fin (2 * m') ↦ ⟨2 * r + i.1, by omega⟩)
      have hMrest : Mrest.IsAlternating := hM.submatrix _
      have hblock :
          hM.pfaffian =
            ((isAlternating_strictUpperNegSign r ℂ).blockDiagEven hMrest).pfaffian := by
        refine Matrix.IsAlternating.pfaffian_eq_of_eq _ _ hm_eq fun i j ↦ ?_
        rw [Matrix.blockDiagEven_apply, hval i j]
        by_cases hi : i.1 < 2 * r <;> by_cases hj : j.1 < 2 * r
        · have hfi : f i = k0 := (hS0_iff i).mpr hi
          have hfj : f j = k0 := (hS0_iff j).mpr hj
          simp only [hfi, hfj, ↓reduceIte, Fin.val_cast, hi, hj, ↓reduceDIte, strictUpperNegSign]
          have h1 : (i < j) ↔ (⟨i.1, hi⟩ : Fin (2 * r)) < ⟨j.1, hj⟩ := Iff.rfl
          have h2 : (j < i) ↔ (⟨j.1, hj⟩ : Fin (2 * r)) < ⟨i.1, hi⟩ := Iff.rfl
          simp only [h1, h2]
        · have hfi : f i = k0 := (hS0_iff i).mpr hi
          have hfj : f j ≠ k0 := fun h ↦ hj ((hS0_iff j).mp h)
          simp only [hfi, hfj.symm, ↓reduceIte, Fin.val_cast, hi, hj, ↓reduceDIte]
        · have hfi : f i ≠ k0 := fun h ↦ hi ((hS0_iff i).mp h)
          have hfj : f j = k0 := (hS0_iff j).mpr hj
          simp only [hfj, hfi, ↓reduceIte, Fin.val_cast, hi, hj, ↓reduceDIte]
        · simp only [Fin.val_cast, hi, hj, ↓reduceDIte, Mrest, Matrix.submatrix_apply]
          have heq_i : (⟨2 * r + (i.1 - 2 * r), by omega⟩ : Fin (2 * m)) = i :=
            Fin.ext (show 2 * r + (i.1 - 2 * r) = i.1 by omega)
          have heq_j : (⟨2 * r + (j.1 - 2 * r), by omega⟩ : Fin (2 * m)) = j :=
            Fin.ext (show 2 * r + (j.1 - 2 * r) = j.1 by omega)
          rw [heq_i, heq_j, hval i j]
      rw [hblock, (isAlternating_strictUpperNegSign r ℂ).pfaffian_blockDiagEven hMrest,
        pfaffian_strictUpperNegSign]
      have hMrest_pf : hMrest.pfaffian = (-1 : ℂ) ^ m' := by
        refine ih m' (by omega) hMrest (fun i ↦ f ⟨2 * r + i.1, by omega⟩)
          (fun a b hab ↦ hmono (Fin.le_def.mpr (by dsimp; omega))) ?_ ?_
        · intro k
          by_cases hk : k = k0
          · subst hk
            have hemp : (Finset.univ.filter fun i : Fin (2 * m') ↦
                f ⟨2 * r + i.1, by omega⟩ = k0) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi
              have := (hS0_iff ⟨2 * r + i.1, by omega⟩).mp (Finset.mem_filter.mp hi).2
              dsimp at this; omega
            rw [hemp, Finset.card_empty]; exact Even.zero
          · have hbij : (Finset.univ.filter fun i : Fin (2 * m') ↦
                f ⟨2 * r + i.1, by omega⟩ = k).card =
                (Finset.univ.filter fun i : Fin (2 * m) ↦ f i = k).card := by
              refine Finset.card_bij
                (fun (i : Fin (2 * m')) _ ↦ (⟨2 * r + i.1, by omega⟩ : Fin (2 * m))) ?_ ?_ ?_
              · intro i hi
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
              · intro a _ b _ h
                exact Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)
              · intro j hj
                have hfj : f j = k := (Finset.mem_filter.mp hj).2
                have hj_ge : 2 * r ≤ j.1 := by
                  by_contra hlt; exact hk (hfj.symm.trans ((hS0_iff j).mpr (by omega)))
                exact ⟨⟨j.1 - 2 * r, by omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    convert hfj using 2; exact Fin.ext (show 2 * r + (j.1 - 2 * r) = j.1 by omega)⟩,
                  Fin.ext (show 2 * r + (j.1 - 2 * r) = j.1 by omega)⟩
            rw [hbij]; exact heven k
        · intro a b
          simp only [Mrest, Matrix.submatrix_apply, hval]
          have hlt : ∀ x y : Fin (2 * m'),
              ((⟨2 * r + x.1, by omega⟩ : Fin (2 * m)) < ⟨2 * r + y.1, by omega⟩) ↔ x < y :=
            fun x y ↦ ⟨fun h ↦ Fin.lt_def.mpr (by have : 2 * r + x.1 < 2 * r + y.1 := h; omega),
              fun h ↦ Fin.lt_def.mpr (show 2 * r + x.1 < 2 * r + y.1 by
                have : x.1 < y.1 := h; omega)⟩
          simp only [hlt]
      rw [hMrest_pf, ← pow_add, ← hm_eq]

end SymplecticPfaffianExpansion

/-! ### Section 2: Kac–Ward Pfaffian and Determinant Formula -/

section KacWardFormula

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Kac–Ward Pfaffian formula**: for any finite simple graph `G` with a straight-line planar
embedding `z : V → ℂ` and directed edge weights `x : G.Dart → ℂ` with undirected product weights
`xUndir d.edge = x d * x d.symm`, the Pfaffian of the alternating Kasteleyn–Kac–Ward matrix
`kacWardSkewMatrix G z x` in the canonical edge-paired ordering `kacWardEdgeEquiv` equals the
even-subgraph partition function `G.evenSubgraphPartition xUndir`. -/
theorem pfaffian_kacWardSkewMatrix_eq_evenSubgraphPartition
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z)
    (x : G.Dart → ℂ) (xUndir : Sym2 V → ℂ)
    (hx : ∀ d : G.Dart, x d * x d.symm = xUndir d.edge) :
    ((isAlternating_kacWardSkewMatrix G hz x).submatrix
      (fun i : Fin (2 * G.edgeFinset.card) ↦
        (kacWardEdgeEquiv G hz (Finset.Subset.refl G.edgeFinset) i).1)).pfaffian =
      G.evenSubgraphPartition xUndir := by
  set m := G.edgeFinset.card
  set e : Fin (2 * m) ≃ SubgraphDart G G.edgeFinset :=
    kacWardEdgeEquiv G hz (Finset.Subset.refl G.edgeFinset)
  let A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    (kacWardSkewMatrix G z x).submatrix (fun i ↦ (e i).1) (fun i ↦ (e i).1)
  have hA : A.IsAlternating := (isAlternating_kacWardSkewMatrix G hz x).submatrix _
  change hA.pfaffian = G.evenSubgraphPartition xUndir
  let B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    fun i j ↦
      if (e i).1.fst = (e j).1.fst ∧ (e i).1 ≠ (e j).1 then
        (if dartAngle z (e i).1 < dartAngle z (e j).1 then -1 else 1) * x (e i).1 * x (e j).1
      else 0
  have hB : B.IsAlternating := by
    rw [Matrix.isAlternating_iff]
    refine ⟨?_, fun i ↦ by simp [B]⟩
    ext i j
    change B j i = -B i j
    dsimp only [B]
    by_cases h : (e i).1.fst = (e j).1.fst ∧ (e i).1 ≠ (e j).1
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.symm⟩]
      rcases lt_or_gt_of_ne (hz.dartAngle_ne h.1 h.2) with hlt | hgt
      · rw [ite_eq_left hlt, ite_eq_right hlt.not_gt]; ring
      · rw [ite_eq_left hgt, ite_eq_right hgt.not_gt]; ring
    · have h' : ¬ ((e j).1.fst = (e i).1.fst ∧ (e j).1 ≠ (e i).1) :=
        fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
      rw [ite_eq_right h, ite_eq_right h', neg_zero]
  have hA_split : A = Matrix.symplecticBlockDiag m ℂ + B := by
    ext i j
    change kacWardSkewMatrix G z x (e i).1 (e j).1 = Matrix.symplecticBlockDiag m ℂ i j + B i j
    rw [Matrix.symplecticBlockDiag_apply]
    dsimp only [B]
    by_cases hsym : (e j).1 = (e i).1.symm
    · have hpair := (kacWardEdgeEquiv_eq_symm_iff G hz (Finset.Subset.refl _) i j).mp hsym
      have hnfst : (e i).1.fst ≠ (e j).1.fst := by rw [hsym]; exact (e i).1.fst_ne_snd
      have hB0 : (if (e i).1.fst = (e j).1.fst ∧ (e i).1 ≠ (e j).1 then
          (if dartAngle z (e i).1 < dartAngle z (e j).1 then -1 else 1) * x (e i).1 * x (e j).1
          else 0) = 0 := ite_eq_right (fun h ↦ hnfst h.1)
      rw [hB0, add_zero, hsym, kacWardSkewMatrix_symm]
      have hne_val : i.1 ≠ j.1 := fun h ↦ hpair.2 (Fin.ext h)
      by_cases hi0 : i.1 % 2 = 0
      · have hj1 : j.1 % 2 = 1 := by omega
        have hi_eq : i = ⟨2 * (i.1 / 2), by omega⟩ := Fin.ext (show i.1 = 2 * (i.1 / 2) by omega)
        have hnot : ¬ 0 < dartAngle z (e i).1 := by
          rw [hi_eq]; exact not_pos_dartAngle_kacWardEdgeEquiv_even G hz _ ⟨i.1 / 2, by omega⟩
        simp [hpair.1, hi0, hj1, hnot]
      · have hi1 : i.1 % 2 = 1 := by omega
        have hj0 : j.1 % 2 = 0 := by omega
        have hj_eq : j = ⟨2 * (j.1 / 2), by omega⟩ := Fin.ext (show j.1 = 2 * (j.1 / 2) by omega)
        have hnot_j : ¬ 0 < dartAngle z (e j).1 := by
          rw [hj_eq]; exact not_pos_dartAngle_kacWardEdgeEquiv_even G hz _ ⟨j.1 / 2, by omega⟩
        have hpos_i : 0 < dartAngle z (e i).1 := by
          rw [← Dart.symm_symm (e i).1, ← hsym]
          exact (dartAngle_symm_pos_iff (hz.dart_snd_ne_fst (e j).1)).mpr hnot_j
        simp [hpair.1, hi1, hj0, hpos_i]
    · have hJ0 : (if i.1 / 2 = j.1 / 2 then
          if i.1 % 2 = 0 ∧ j.1 % 2 = 1 then (1 : ℂ)
          else if i.1 % 2 = 1 ∧ j.1 % 2 = 0 then -1 else 0 else 0) = 0 := by
        by_cases hdiv : i.1 / 2 = j.1 / 2
        · have hEq : i = j := by
            by_contra hne
            exact hsym ((kacWardEdgeEquiv_eq_symm_iff G hz (Finset.Subset.refl _) i j).mpr
              ⟨hdiv, hne⟩)
          subst hEq; simp only [↓reduceIte]; split_ifs <;> first | rfl | omega
        · simp [hdiv]
      rw [hJ0, zero_add]
      by_cases h : (e i).1.fst = (e j).1.fst ∧ (e i).1 ≠ (e j).1
      · rw [ite_eq_left h, kacWardSkewMatrix_same_fst G z x h.1 h.2]
      · rw [ite_eq_right h]
        by_cases heq : (e i).1 = (e j).1
        · rw [heq, kacWardSkewMatrix_diag]
        · have hnfst : (e i).1.fst ≠ (e j).1.fst := fun hf ↦ h ⟨hf, heq⟩
          exact kacWardSkewMatrix_other G z x hsym hnfst
  have hpf_exp :
      hA.pfaffian = ∑ S : Finset (Fin m), (hB.submatrix (doubledOrderEmb S)).pfaffian := by
    have h1 : hA.pfaffian = ((Matrix.isAlternating_symplecticBlockDiag m ℂ).add hB).pfaffian :=
      Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl fun i j ↦ congrFun (congrFun hA_split i) j
    rw [h1, pfaffian_symplecticBlockDiag_add hB]
  rw [hpf_exp, evenSubgraphPartition_def]
  let eEdge : Fin m ≃ {ed : Sym2 V // ed ∈ G.edgeFinset} :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe G.edgeFinset)).symm
  let imgEdge : Finset (Fin m) → Finset (Sym2 V) := fun S ↦ S.image fun k ↦ (eEdge k).1
  have himg_sub : ∀ S : Finset (Fin m), imgEdge S ⊆ G.edgeFinset := fun S x hx ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx; exact (eEdge k).2
  have himg_card : ∀ S : Finset (Fin m), (imgEdge S).card = S.card := fun S ↦
    Finset.card_image_of_injective S fun _ _ h ↦ eEdge.injective (Subtype.ext h)
  have hterm : ∀ S : Finset (Fin m),
      (hB.submatrix (doubledOrderEmb S)).pfaffian =
        if imgEdge S ∈ G.evenSubgraphs then ∏ ed ∈ imgEdge S, xUndir ed else 0 := by
    intro S
    set ω := imgEdge S
    have hω : ω ⊆ G.edgeFinset := himg_sub S
    have hmem_ω : ∀ i : Fin (2 * S.card), (e (doubledOrderEmb S i)).1.edge ∈ ω := fun i ↦ by
      set k := S.orderEmbOfFin rfl ⟨i.1 / 2, by omega⟩
      have hkS : k ∈ S := Finset.orderEmbOfFin_mem S rfl _
      have he_val : (e (doubledOrderEmb S i)).1.edge = (eEdge k).1 := by
        have hpair : ((finCongr (Nat.mul_comm 2 m)).trans finProdFinEquiv.symm)
            (doubledOrderEmb S i) = (k, ⟨i.1 % 2, by omega⟩) := by
          have h1 : finProdFinEquiv (k, (⟨i.1 % 2, by omega⟩ : Fin 2)) =
              finCongr (Nat.mul_comm 2 m) (doubledOrderEmb S i) := by
            apply Fin.ext
            simp only [finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
              doubledOrderEmb_def]
            omega
          rw [Equiv.trans_apply, ← h1, Equiv.symm_apply_apply]
        have hstep : (e (doubledOrderEmb S i)).1 =
            (subgraphDartProdEquiv G hz (Finset.Subset.refl G.edgeFinset)
              (k, ⟨i.1 % 2, by omega⟩)).1 := by
          rw [← hpair]
          simp only [e, kacWardEdgeEquiv_def, Equiv.trans_apply]
        rw [hstep, subgraphDartProdEquiv_apply_val]
        split_ifs <;> simp [eEdge, negHalfDart_edge]
      rw [he_val]
      exact Finset.mem_image.mpr ⟨k, hkS, rfl⟩
    let eS_fun : Fin (2 * S.card) → SubgraphDart G ω :=
      fun i ↦ ⟨(e (doubledOrderEmb S i)).1, hmem_ω i⟩
    have heS_inj : Function.Injective eS_fun := fun i j h ↦ by
      have hval := congrArg Subtype.val h
      have he_eq : doubledOrderEmb S i = doubledOrderEmb S j := e.injective (Subtype.ext hval)
      have hdiv_mod : (S.orderEmbOfFin rfl ⟨i.1 / 2, by omega⟩).1 * 2 + i.1 % 2 =
          (S.orderEmbOfFin rfl ⟨j.1 / 2, by omega⟩).1 * 2 + j.1 % 2 := by
        have := congrArg Fin.val he_eq
        simp only [doubledOrderEmb_def] at this; omega
      have hk_eq : (S.orderEmbOfFin rfl ⟨i.1 / 2, by omega⟩) =
          (S.orderEmbOfFin rfl ⟨j.1 / 2, by omega⟩) := Fin.ext (by omega)
      have hdiv_eq : i.1 / 2 = j.1 / 2 := congrArg Fin.val ((S.orderEmbOfFin rfl).injective hk_eq)
      exact Fin.ext (by omega)
    let eS : Fin (2 * S.card) ≃ SubgraphDart G ω :=
      Equiv.ofBijective eS_fun ((Fintype.bijective_iff_injective_and_card eS_fun).mpr
        ⟨heS_inj, by rw [Fintype.card_fin, card_subgraphDart G hz hω, himg_card]⟩)
    by_cases hω_even : ω ∈ G.evenSubgraphs
    · rw [ite_eq_left hω_even]
      have hcard_S : ω.card = S.card := himg_card S
      let cFin : Fin (2 * ω.card) ≃ Fin (2 * S.card) := finCongr (by rw [hcard_S])
      let eS' : Fin (2 * ω.card) ≃ SubgraphDart G ω := cFin.trans eS
      have hpf_cast : (hB.submatrix (doubledOrderEmb S)).pfaffian =
          ((hB.submatrix (doubledOrderEmb S)).submatrix cFin).pfaffian :=
        Matrix.IsAlternating.pfaffian_eq_of_eq _ _ hcard_S.symm fun i j ↦ by
          simp only [Matrix.submatrix_apply, cFin, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
      rw [hpf_cast]
      set B_S : Matrix (Fin (2 * ω.card)) (Fin (2 * ω.card)) ℂ :=
        (B.submatrix (doubledOrderEmb S) (doubledOrderEmb S)).submatrix cFin cFin
      have hB_S : B_S.IsAlternating := (hB.submatrix _).submatrix _
      let π_edge : Equiv.Perm (Fin (2 * ω.card)) := (kacWardEdgeEquiv G hz hω).trans eS'.symm
      have hπ_edge_sign : Equiv.Perm.sign π_edge = 1 := by
        let ψ : Fin (2 * ω.card) ≃ Fin ω.card × Fin 2 :=
          (finCongr (Nat.mul_comm 2 ω.card)).trans finProdFinEquiv.symm
        let eEdgeω : Fin ω.card ≃ {ed : Sym2 V // ed ∈ ω} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe ω)).symm
        let τFun : Fin ω.card → Fin ω.card := fun r ↦
          let ed := (eEdgeω r).1
          let k : Fin m := eEdge.symm ⟨ed, hω (eEdgeω r).2⟩
          have hkS : k ∈ S := by
            obtain ⟨k', hk', hek'⟩ := Finset.mem_image.mp (eEdgeω r).2
            have : k = k' := eEdge.injective (Subtype.ext (by
              have := congrArg Subtype.val (eEdge.apply_symm_apply ⟨ed, hω (eEdgeω r).2⟩)
              exact this.trans hek'.symm))
            rwa [this]
          Fin.cast hcard_S.symm ((S.orderIsoOfFin rfl).symm ⟨k, hkS⟩)
        have hτInj : Function.Injective τFun := fun r₁ r₂ h ↦ by
          have h1 : (S.orderIsoOfFin rfl).symm _ = (S.orderIsoOfFin rfl).symm _ :=
            (Fin.cast_injective hcard_S.symm) h
          have h2 := congrArg Subtype.val ((S.orderIsoOfFin rfl).symm.injective h1)
          have h3 := congrArg Subtype.val (eEdge.symm.injective h2)
          exact eEdgeω.injective (Subtype.ext h3)
        let τ : Equiv.Perm (Fin ω.card) :=
          Equiv.ofBijective τFun ((Fintype.bijective_iff_injective_and_card τFun).mpr ⟨hτInj, rfl⟩)
        have hπ_eq : π_edge = (ψ.trans (Equiv.prodCongr τ (Equiv.refl (Fin 2)))).trans ψ.symm := by
          apply Equiv.ext; intro i
          apply eS'.injective; apply Subtype.ext
          have hL : (eS' (π_edge i)).1 = (kacWardEdgeEquiv G hz hω i).1 := by simp [π_edge]
          rw [hL]
          obtain ⟨r, b, hψi⟩ : ∃ r b, ψ i = (r, b) := ⟨(ψ i).1, (ψ i).2, rfl⟩
          have hL' : (kacWardEdgeEquiv G hz hω i).1 = (subgraphDartProdEquiv G hz hω (r, b)).1 := by
            rw [kacWardEdgeEquiv_def]; change (subgraphDartProdEquiv G hz hω (ψ i)).1 = _
            rw [hψi]
          rw [hL', subgraphDartProdEquiv_apply_val]
          have hR_idx : (((ψ.trans (Equiv.prodCongr τ (Equiv.refl (Fin 2)))).trans ψ.symm) i) =
              ψ.symm (τ r, b) := by simp [hψi]
          rw [hR_idx]
          set j : Fin (2 * S.card) := finCongr (by rw [hcard_S]) (ψ.symm (τ r, b))
          have hj_val : j.1 = 2 * (τ r).1 + b.1 := by
            simp only [j, finCongr_apply, Fin.val_cast, ψ, Equiv.symm_trans_apply, Equiv.symm_symm,
              finCongr_symm, finProdFinEquiv, Equiv.coe_fn_mk]
            have := b.2; omega
          have hR_pair : ((finCongr (Nat.mul_comm 2 m)).trans finProdFinEquiv.symm)
              (doubledOrderEmb S j) = (S.orderEmbOfFin rfl ⟨(τ r).1, by omega⟩, b) := by
            have h1 : finProdFinEquiv (S.orderEmbOfFin rfl ⟨(τ r).1, by omega⟩, b) =
                finCongr (Nat.mul_comm 2 m) (doubledOrderEmb S j) := by
              apply Fin.ext
              simp only [finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply, Fin.val_cast,
                doubledOrderEmb_def]
              have hb := b.2
              have hdiv : j.1 / 2 = (τ r).1 := by omega
              have hmod : j.1 % 2 = b.1 := by omega
              have hfin : (⟨j.1 / 2, by omega⟩ : Fin S.card) = ⟨(τ r).1, by omega⟩ := Fin.ext hdiv
              rw [hfin, hmod]; omega
            rw [Equiv.trans_apply, ← h1, Equiv.symm_apply_apply]
          have hR_dart : (eS' (ψ.symm (τ r, b))).1 =
              (subgraphDartProdEquiv G hz (Finset.Subset.refl G.edgeFinset)
                (S.orderEmbOfFin rfl ⟨(τ r).1, by omega⟩, b)).1 := by
            change (kacWardEdgeEquiv G hz (Finset.Subset.refl G.edgeFinset)
              (doubledOrderEmb S j)).1 = _
            rw [kacWardEdgeEquiv_def]
            change (subgraphDartProdEquiv G hz (Finset.Subset.refl G.edgeFinset)
              (((finCongr (Nat.mul_comm 2 m)).trans finProdFinEquiv.symm)
                (doubledOrderEmb S j))).1 = _
            rw [hR_pair]
          rw [hR_dart, subgraphDartProdEquiv_apply_val]
          have hedge_eq : (eEdge (S.orderEmbOfFin rfl ⟨(τ r).1, by omega⟩)).1 = (eEdgeω r).1 := by
            have hord : S.orderEmbOfFin rfl ⟨(τ r).1, by omega⟩ =
                eEdge.symm ⟨(eEdgeω r).1, hω (eEdgeω r).2⟩ := by
              have hτ_val : (⟨(τ r).1, by omega⟩ : Fin S.card) =
                  (S.orderIsoOfFin rfl).symm ⟨eEdge.symm ⟨(eEdgeω r).1, hω (eEdgeω r).2⟩, by
                    obtain ⟨k', hk', hek'⟩ := Finset.mem_image.mp (eEdgeω r).2
                    have : eEdge.symm ⟨(eEdgeω r).1, hω (eEdgeω r).2⟩ = k' :=
                      eEdge.injective (Subtype.ext (by
                        have := congrArg Subtype.val
                          (eEdge.apply_symm_apply ⟨(eEdgeω r).1, hω (eEdgeω r).2⟩)
                        exact this.trans hek'.symm))
                    rwa [this]⟩ := Fin.ext rfl
              rw [hτ_val]
              exact congrArg Subtype.val ((S.orderIsoOfFin rfl).apply_symm_apply _)
            rw [hord]
            exact congrArg Subtype.val (eEdge.apply_symm_apply _)
          have hnhd : ∀ {e₁ e₂ : Sym2 V} (h₁ : e₁ ∈ G.edgeSet) (h₂ : e₂ ∈ G.edgeSet), e₁ = e₂ →
              (if b = 0 then negHalfDart z h₁ else (negHalfDart z h₁).symm) =
              (if b = 0 then negHalfDart z h₂ else (negHalfDart z h₂).symm) := by
            rintro e₁ _ h₁ h₂ rfl; rfl
          exact hnhd _ _ hedge_eq.symm
        rw [hπ_eq, Equiv.Perm.sign_trans_trans_symm]
        change Equiv.Perm.sign (Equiv.prodCongrLeft fun _ : Fin 2 ↦ τ) = 1
        rw [Equiv.Perm.sign_prodCongrLeft, Fin.prod_univ_two, ← sq, Int.units_sq]
      let σ_tot : Equiv.Perm (Fin (2 * ω.card)) := (kacWardVertexEquiv G hz hω).trans eS'.symm
      have hσ_tot_eq : σ_tot = (kacWardReorderPerm G hz hω).trans π_edge := by
        apply Equiv.ext; intro i; simp [σ_tot, kacWardReorderPerm_def, π_edge]
      have hσ_tot_sign : Equiv.Perm.sign σ_tot = Equiv.Perm.sign (kacWardReorderPerm G hz hω) := by
        rw [hσ_tot_eq, Equiv.Perm.sign_trans, hπ_edge_sign, one_mul]
      have hreind_vtx : (hB_S.submatrix σ_tot).pfaffian =
          (Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℂ) * hB_S.pfaffian := by
        rw [pfaffian_submatrix_perm hB_S σ_tot, hσ_tot_sign]
      let eV := kacWardVertexEquiv G hz hω
      let U : Matrix (Fin (2 * ω.card)) (Fin (2 * ω.card)) ℂ :=
        fun i j ↦ if (eV i).1.fst = (eV j).1.fst then
          (if i < j then -1 else if j < i then 1 else 0) else 0
      have hU : U.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
        ext i j; change U j i = -U i j; dsimp only [U]
        by_cases h : (eV i).1.fst = (eV j).1.fst
        · rw [ite_eq_left h.symm, ite_eq_left h]
          rcases lt_trichotomy i j with hlt | rfl | hgt
          · simp [hlt, hlt.not_gt]
          · simp
          · simp [hgt, hgt.not_gt]
        · rw [ite_eq_right (Ne.symm h), ite_eq_right h, neg_zero],
        fun i ↦ by simp [U]⟩
      let Mdiag : Matrix (Fin (2 * ω.card)) (Fin (2 * ω.card)) ℂ :=
        fun i j ↦ x (eV i).1 * U i j * x (eV j).1
      have hMdiag : Mdiag.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
        ext i j; change Mdiag j i = -Mdiag i j; dsimp only [Mdiag]
        rw [hU.apply_symm i j]; ring,
        fun i ↦ by dsimp only [Mdiag]; rw [hU.diag_eq_zero]; ring⟩
      have hBS_eq_diag : B_S.submatrix σ_tot σ_tot = Mdiag := by
        ext i j
        have he_i : (e (doubledOrderEmb S (cFin (σ_tot i)))).1 = (eV i).1 :=
          congrArg Subtype.val (show eS' (σ_tot i) = eV i by simp [σ_tot, eV])
        have he_j : (e (doubledOrderEmb S (cFin (σ_tot j)))).1 = (eV j).1 :=
          congrArg Subtype.val (show eS' (σ_tot j) = eV j by simp [σ_tot, eV])
        change B (doubledOrderEmb S (cFin (σ_tot i)))
            (doubledOrderEmb S (cFin (σ_tot j))) = Mdiag i j
        dsimp only [B, Mdiag, U]
        rw [he_i, he_j]
        by_cases hfst : (eV i).1.fst = (eV j).1.fst
        · by_cases heq : i = j
          · subst heq; simp
          · have hne : (eV i).1 ≠ (eV j).1 := fun h ↦ heq (eV.injective (Subtype.ext h))
            rw [ite_eq_left ⟨hfst, hne⟩, ite_eq_left hfst]
            have hlt_iff := kacWardVertexEquiv_lt_iff_dartAngle_lt G hz hω hfst
            rcases lt_or_gt_of_ne heq with hlt | hgt
            · rw [ite_eq_left hlt, ite_eq_left (hlt_iff.mp hlt)]; ring
            · rw [ite_eq_right hgt.not_gt, ite_eq_left hgt,
                ite_eq_right (mt hlt_iff.mpr hgt.not_gt)]
              ring
        · simp [hfst]
      have hU_pf : hU.pfaffian = (-1 : ℂ) ^ ω.card := by
        refine pfaffian_contiguous_strictUpperNegSign hU
          (fun i ↦ (Fintype.equivFin V (eV i).1.fst).1) ?_ ?_ ?_
        · intro i j hij
          rcases hij.eq_or_lt with rfl | hlt
          · exact le_rfl
          · have hkey := kacWardVertexEquiv_strictMono G hz hω hlt
            rw [kacWardDartKey_lt_iff] at hkey
            rcases hkey with h1 | ⟨h1, _⟩
            · exact le_of_lt h1
            · change (Fintype.equivFin V (eV i).1.fst).1 ≤ (Fintype.equivFin V (eV j).1.fst).1
              have h1' : (eV i).1.fst = (eV j).1.fst := h1
              rw [h1']
        · intro k
          by_cases hk : k < Fintype.card V
          · set v : V := (Fintype.equivFin V).symm ⟨k, hk⟩
            have hbij : (Finset.univ.filter fun i : Fin (2 * ω.card) ↦
                (Fintype.equivFin V (eV i).1.fst).1 = k).card = (ω.filter (v ∈ ·)).card := by
              refine Finset.card_bij (fun i _ ↦ (eV i).1.edge) ?_ ?_ ?_
              · intro i hi
                have hf : (eV i).1.fst = v := by
                  have h1 : Fintype.equivFin V (eV i).1.fst = ⟨k, hk⟩ :=
                    Fin.ext (Finset.mem_filter.mp hi).2
                  exact (Fintype.equivFin V).injective (h1.trans (Equiv.apply_symm_apply _ _).symm)
                exact Finset.mem_filter.mpr ⟨(eV i).2, hf ▸ Sym2.mem_mk_left _ _⟩
              · intro i₁ hi₁ i₂ hi₂ heq
                have hf₁ : (eV i₁).1.fst = v := by
                  have h1 : Fintype.equivFin V (eV i₁).1.fst = ⟨k, hk⟩ :=
                    Fin.ext (Finset.mem_filter.mp hi₁).2
                  exact (Fintype.equivFin V).injective (h1.trans (Equiv.apply_symm_apply _ _).symm)
                have hf₂ : (eV i₂).1.fst = v := by
                  have h1 : Fintype.equivFin V (eV i₂).1.fst = ⟨k, hk⟩ :=
                    Fin.ext (Finset.mem_filter.mp hi₂).2
                  exact (Fintype.equivFin V).injective (h1.trans (Equiv.apply_symm_apply _ _).symm)
                apply eV.injective; apply Subtype.ext
                rcases (dart_edge_eq_iff (eV i₁).1 (eV i₂).1).mp heq with h | h
                · exact h
                · exact absurd (by rw [← Dart.fst_symm, ← h, hf₁, hf₂]) (eV i₂).1.snd_ne_fst
              · intro ed hed
                obtain ⟨hedω, hved⟩ := Finset.mem_filter.mp hed
                obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hved
                let d : SubgraphDart G ω := ⟨⟨(v, w), G.mem_edgeFinset.mp (hω hedω)⟩, hedω⟩
                refine ⟨eV.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · simp [eV, d, v]
                · rw [Equiv.apply_symm_apply]; rfl
            rw [hbij]; exact ((mem_evenSubgraphs_iff G).mp hω_even).2 v
          · have hemp : (Finset.univ.filter fun i : Fin (2 * ω.card) ↦
                (Fintype.equivFin V (eV i).1.fst).1 = k) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro i hi
              have := (Fintype.equivFin V (eV i).1.fst).2
              have := (Finset.mem_filter.mp hi).2; omega
            rw [hemp, Finset.card_empty]; exact Even.zero
        · intro i j
          have heq_iff : (Fintype.equivFin V (eV i).1.fst).1 = (Fintype.equivFin V (eV j).1.fst).1 ↔
              (eV i).1.fst = (eV j).1.fst :=
            Fin.ext_iff.symm.trans (Fintype.equivFin V).injective.eq_iff
          simp only [U, heq_iff]
      have hBS_vtx_pf : (hB_S.submatrix σ_tot).pfaffian =
          (∏ i : Fin (2 * ω.card), x (eV i).1) * (-1 : ℂ) ^ ω.card := by
        have hEq : (hB_S.submatrix σ_tot).pfaffian = hMdiag.pfaffian :=
          Matrix.IsAlternating.pfaffian_eq_of_eq _ _ rfl
            fun i j ↦ congrFun (congrFun hBS_eq_diag i) j
        rw [hEq, pfaffian_diagonal_congr hU (fun i ↦ x (eV i).1), hU_pf]
      have hprod_x : (∏ i : Fin (2 * ω.card), x (eV i).1) = ∏ ed ∈ ω, xUndir ed := by
        rw [Equiv.prod_comp eV (fun d : SubgraphDart G ω ↦ x d.1),
          ← Equiv.prod_comp (subgraphDartProdEquiv G hz hω)
            (fun d : SubgraphDart G ω ↦ x d.1),
          Fintype.prod_prod_type]
        let eEdgeω : Fin ω.card ≃ {ed : Sym2 V // ed ∈ ω} :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe ω)).symm
        have hpair_prod : ∀ k : Fin ω.card,
            (∏ b : Fin 2, x (subgraphDartProdEquiv G hz hω (k, b)).1) =
              xUndir (eEdgeω k).1 := by
          intro k
          rw [Fin.prod_univ_two, subgraphDartProdEquiv_apply_val, subgraphDartProdEquiv_apply_val]
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          simp only [↓reduceIte, h10, hx, negHalfDart_edge]; rfl
        simp_rw [hpair_prod]
        rw [Equiv.prod_comp eEdgeω (fun ed : {ed : Sym2 V // ed ∈ ω} ↦ xUndir ed.1)]
        exact Finset.prod_coe_sort ω xUndir
      have hsign1 : kacWardSign G hz hω = 1 := kacWardSign_evenSubgraph_eq_one G hz hω_even
      have hsign_eq :
          (Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℂ) * (-1 : ℂ) ^ ω.card = 1 := by
        have h1 : ((kacWardSign G hz hω : ℤ) : ℂ) = 1 := by rw [hsign1]; simp
        rw [kacWardSign_def] at h1
        simpa using h1
      have hsq_sign : (Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℂ) *
          (Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℂ) = 1 := by
        have h1 : (Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℤ) *
            (Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℤ) = 1 := by
          rw [← Units.val_mul, ← sq, Int.units_sq]; rfl
        exact_mod_cast h1
      calc
        hB_S.pfaffian = (Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℂ) *
            ((Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℂ) * hB_S.pfaffian) := by
              rw [← mul_assoc, hsq_sign, one_mul]
        _ = (Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℂ) *
            ((∏ ed ∈ ω, xUndir ed) * (-1 : ℂ) ^ ω.card) := by
              rw [← hreind_vtx, hBS_vtx_pf, hprod_x]
        _ = ((Equiv.Perm.sign (kacWardReorderPerm G hz hω) : ℂ) * (-1 : ℂ) ^ ω.card) *
            ∏ ed ∈ ω, xUndir ed := by ring
        _ = ∏ ed ∈ ω, xUndir ed := by rw [hsign_eq, one_mul]
    · rw [ite_eq_right hω_even]
      have hnot_all : ¬ ∀ v : V, Even (ω.filter (v ∈ ·)).card := fun hall ↦
        hω_even ((mem_evenSubgraphs_iff G).mpr ⟨hω, hall⟩)
      push Not at hnot_all
      obtain ⟨v, hodd⟩ := hnot_all
      refine pfaffian_eq_zero_of_odd_block (hB.submatrix (doubledOrderEmb S))
        (fun i ↦ (e (doubledOrderEmb S i)).1.fst)
        (fun i j hne ↦ by
          dsimp only [B]; exact ite_eq_right (fun h ↦ hne h.1))
        (a := v) ?_
      have hbij : (Finset.univ.filter fun i : Fin (2 * S.card) ↦
          (e (doubledOrderEmb S i)).1.fst = v).card = (ω.filter (v ∈ ·)).card := by
        refine Finset.card_bij (fun i _ ↦ (eS i).1.edge) ?_ ?_ ?_
        · intro i hi
          have hf : (eS i).1.fst = v := (Finset.mem_filter.mp hi).2
          exact Finset.mem_filter.mpr ⟨(eS i).2, hf ▸ Sym2.mem_mk_left _ _⟩
        · intro i₁ hi₁ i₂ hi₂ heq
          have hf₁ : (eS i₁).1.fst = v := (Finset.mem_filter.mp hi₁).2
          have hf₂ : (eS i₂).1.fst = v := (Finset.mem_filter.mp hi₂).2
          apply eS.injective; apply Subtype.ext
          rcases (dart_edge_eq_iff (eS i₁).1 (eS i₂).1).mp heq with h | h
          · exact h
          · exact absurd (by rw [← Dart.fst_symm, ← h, hf₁, hf₂]) (eS i₂).1.snd_ne_fst
        · intro ed hed
          obtain ⟨hedω, hved⟩ := Finset.mem_filter.mp hed
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hved
          let d : SubgraphDart G ω := ⟨⟨(v, w), G.mem_edgeFinset.mp (hω hedω)⟩, hedω⟩
          refine ⟨eS.symm d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
          · have : (e (doubledOrderEmb S (eS.symm d))).1 = d.1 :=
              congrArg Subtype.val (eS.apply_symm_apply d)
            rw [this]
          · rw [Equiv.apply_symm_apply]; rfl
      rwa [hbij]
  simp_rw [hterm]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun S _ ↦ imgEdge S) ?_ ?_ ?_ ?_
  · intro S hS; exact (Finset.mem_filter.mp hS).2
  · intro S₁ _ S₂ _ h
    exact Finset.image_injective (fun _ _ h' ↦ eEdge.injective (Subtype.ext h')) h
  · intro ω hω
    have hω_sub : ω ⊆ G.edgeFinset := ((mem_evenSubgraphs_iff G).mp hω).1
    let S : Finset (Fin m) := Finset.univ.filter fun k ↦ (eEdge k).1 ∈ ω
    have himgS : imgEdge S = ω := by
      ext ed; simp only [imgEdge, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rintro ⟨k, hk, rfl⟩; exact hk, fun hed ↦ ?_⟩
      exact ⟨eEdge.symm ⟨ed, hω_sub hed⟩, by simp [hed], by simp⟩
    exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, himgS.symm ▸ hω⟩, himgS⟩
  · intro _ _; rfl

/-- **The Kac–Ward determinant formula**: for every finite simple graph `G` with a straight-line
planar embedding `z : V → ℂ`, directed edge weights `x : G.Dart → ℂ`, and undirected weights
`xUndir : Sym2 V → ℂ` satisfying `x d * x d.symm = xUndir d.edge` for every dart `d`,
`(1 - G.kacWardMatrix z x).det = (G.evenSubgraphPartition xUndir) ^ 2`. -/
theorem det_one_sub_kacWardMatrix_eq_sq
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z)
    (x : G.Dart → ℂ) (xUndir : Sym2 V → ℂ)
    (hx : ∀ d : G.Dart, x d * x d.symm = xUndir d.edge) :
    (1 - G.kacWardMatrix z x).det = (G.evenSubgraphPartition xUndir) ^ 2 := by
  let eFull : Fin (2 * G.edgeFinset.card) ≃ G.Dart :=
    (kacWardEdgeEquiv G hz (Finset.Subset.refl G.edgeFinset)).trans
      { toFun := Subtype.val
        invFun := fun d ↦ ⟨d, G.mem_edgeFinset.mpr d.edge_mem⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  let A : Matrix (Fin (2 * G.edgeFinset.card)) (Fin (2 * G.edgeFinset.card)) ℂ :=
    (kacWardSkewMatrix G z x).submatrix eFull eFull
  have hA : A.IsAlternating := (isAlternating_kacWardSkewMatrix G hz x).submatrix eFull
  have hdet_eq : (kacWardSkewMatrix G z x).det = A.det := by
    have hreind : Matrix.reindex eFull.symm eFull.symm (kacWardSkewMatrix G z x) = A := by
      ext i j; rfl
    rw [← Matrix.det_reindex_self eFull.symm (kacWardSkewMatrix G z x), hreind]
  have hpf : hA.pfaffian = G.evenSubgraphPartition xUndir :=
    pfaffian_kacWardSkewMatrix_eq_evenSubgraphPartition G hz x xUndir hx
  rw [← det_kacWardSkewMatrix_eq_det_one_sub_kacWardMatrix G hz x, hdet_eq,
    ← hA.pfaffian_sq_eq_det, hpf]

/-- **Null-eigenvector criterion for Ising partition-function zeros**: under the hypotheses of the
Kac–Ward formula, `G.evenSubgraphPartition xUndir = 0` if and only if `G.kacWardMatrix z x` has a
nonzero fixed vector `φ ≠ 0` with `G.kacWardMatrix z x *ᵥ φ = φ`. -/
theorem evenSubgraphPartition_eq_zero_iff_exists_kacWardMatrix_fixed
    (G : SimpleGraph V) [DecidableRel G.Adj] {z : V → ℂ}
    (hz : G.IsStraightLinePlanarEmbedding z)
    (x : G.Dart → ℂ) (xUndir : Sym2 V → ℂ)
    (hx : ∀ d : G.Dart, x d * x d.symm = xUndir d.edge) :
    G.evenSubgraphPartition xUndir = 0 ↔
      ∃ φ : G.Dart → ℂ, φ ≠ 0 ∧ G.kacWardMatrix z x *ᵥ φ = φ := by
  have hdet : (1 - G.kacWardMatrix z x).det = 0 ↔ G.evenSubgraphPartition xUndir = 0 := by
    rw [det_one_sub_kacWardMatrix_eq_sq G hz x xUndir hx, sq_eq_zero_iff]
  rw [← hdet, Matrix.exists_mulVec_eq_zero_iff.symm]
  constructor
  · rintro ⟨φ, hφ0, hmul⟩
    refine ⟨φ, hφ0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hmul
    exact hmul.symm
  · rintro ⟨φ, hφ0, hfix⟩
    refine ⟨φ, hφ0, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hfix, sub_self]

/-- Concrete `[Nontrivial]` witness of the Kac–Ward determinant formula on the triangle `K₃`
embedded at `0, 1, i`. -/
theorem det_one_sub_kacWardMatrix_completeGraph_fin3
    (x : (⊤ : SimpleGraph (Fin 3)).Dart → ℂ) (xUndir : Sym2 (Fin 3) → ℂ)
    (hx : ∀ d : (⊤ : SimpleGraph (Fin 3)).Dart, x d * x d.symm = xUndir d.edge) :
    (1 - (⊤ : SimpleGraph (Fin 3)).kacWardMatrix ![0, 1, Complex.I] x).det =
      (1 + xUndir s(0, 1) * xUndir s(1, 2) * xUndir s(2, 0)) ^ 2 := by
  rw [det_one_sub_kacWardMatrix_eq_sq (⊤ : SimpleGraph (Fin 3))
      isStraightLinePlanarEmbedding_completeGraph_fin3 x xUndir hx,
    evenSubgraphPartition_completeGraph_fin3]

end KacWardFormula

end SimpleGraph
