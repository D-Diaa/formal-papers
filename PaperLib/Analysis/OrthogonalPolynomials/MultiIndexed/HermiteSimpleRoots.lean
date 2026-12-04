module

public import PaperLib.Analysis.ODE.CrumDarboux
public import PaperLib.Analysis.ODE.Sturm
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.Hermite
public import PaperLib.Analysis.OrthogonalPolynomials.MultiIndexed.HermiteEigen

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Polynomial.Order
import Mathlib.LinearAlgebra.Vandermonde
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Even Partition Parity, Simple Real Roots, and Root-Interval Eigenfunction Signs

Algebraic and Sturm–Liouville spectral prerequisites for multi-indexed exceptional Hermite
polynomials attached to even partitions `Polynomial.IsEvenPartition lam`:

1. Inductive pair decomposition of even partitions, total weight parity, recursive `Fin.snoc`
   seed-degree formulas, and strict positivity of `P_{λ, m}^{seed, ℝ}` leading coefficients for all
   even partitions and all non-seed degrees `m`.
2. Sturm–Liouville quasi-derivative formulation of `exceptionalHermiteEigen lam m`, zero
   simplicity of real roots of `P_{λ, m}^{seed, ℝ}` when `H_λ^ℝ` does not vanish on `ℝ`, clean
   simple-root polynomial factorization with everywhere-positive remainder, and exact sign laws
   between roots and for derivatives at roots.

## Main declarations

* `Polynomial.isEvenPartition_cases`, `Polynomial.even_sum_of_isEvenPartition`,
  `Polynomial.partitionSeedDeg_cons_cons`, `Polynomial.partitionSeedDeg_lt_add_length`,
  `Polynomial.even_natDegree_sub_nonSeed_count`,
  `Polynomial.leadingCoeff_exceptionalHermitePolyBySeedR_pos_of_isEvenPartition`: inductive
  even-partition structure, parity of `deg P_{λ, m} - #{k < m | non-seed}`, and Vandermonde
  positivity of leading coefficients.
* `Polynomial.isSturmLiouvilleSolOn_exceptionalHermiteEigen`,
  `Polynomial.exceptionalHermitePolyBySeedR_derivative_ne_zero_of_root`,
  `Polynomial.eq_prod_roots_mul_pos_of_simple`,
  `Polynomial.negOnePow_mul_eigen_pos_of_between_roots`,
  `Polynomial.negOnePow_mul_deriv_eigen_pos_at_root`: Sturm–Liouville simplicity of real roots
  and alternating sign laws across root intervals and root derivatives.
-/

public section

open PaperLib.Polynomial

noncomputable section

open Finset Filter Set
open scoped ContDiff Matrix Nat Topology

namespace Polynomial

/-! ### 1. Even Partitions, Vandermonde Positivity, and Degree Parity -/

section EvenPartitionAlgebra

/-- Every even partition is either empty `[]` or of the form `a :: a :: rest` with `0 < a`, all
parts of `rest` bounded by `a`, and `rest` again an even partition. -/
theorem isEvenPartition_cases {lam : List ℕ} (hlam : IsEvenPartition lam) :
    lam = [] ∨ ∃ (a : ℕ) (rest : List ℕ), 0 < a ∧ (∀ x ∈ rest, x ≤ a) ∧
      IsEvenPartition rest ∧ lam = a :: a :: rest := by
  have hlam' := (isEvenPartition_iff lam).mp hlam
  rcases lam with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact Or.inl rfl
  · exfalso
    have hev : Even ([a] : List ℕ).length := hlam'.2.1
    simp at hev
  · right
    have hab : a = b := by
      have h0 := hlam'.2.2 0 (by simp)
      simpa using h0
    subst hab
    have hdec := (isDecreasingPartition_iff _).mp hlam'.1
    have ha_pos : 0 < a := hdec.1 a (by simp)
    have hpair : (a :: a :: rest).Pairwise (· ≥ ·) :=
      List.isChain_iff_pairwise.mp hdec.2
    have hrest_pair : rest.Pairwise (· ≥ ·) :=
      ((List.pairwise_cons.mp hpair).2).tail
    have hle : ∀ x ∈ rest, x ≤ a := fun x hx ↦
      (List.pairwise_cons.mp hpair).1 x (by simp [hx])
    have hdec_rest : IsDecreasingPartition rest :=
      (isDecreasingPartition_iff rest).mpr
        ⟨fun x hx ↦ hdec.1 x (by simp [hx]), List.isChain_iff_pairwise.mpr hrest_pair⟩
    have hev_rest : Even rest.length := by
      obtain ⟨t, ht⟩ := hlam'.2.1
      simp only [List.length_cons] at ht
      exact ⟨t - 1, by omega⟩
    have hmatch : ∀ k, 2 * k + 1 < rest.length → rest[2 * k]? = rest[2 * k + 1]? := by
      intro k hk
      have h := hlam'.2.2 (k + 1) (by simp; omega)
      simpa [show 2 * (k + 1) = 2 * k + 2 by ring,
        show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring] using h
    exact ⟨a, rest, ha_pos, hle, (isEvenPartition_iff rest).mpr ⟨hdec_rest, hev_rest, hmatch⟩, rfl⟩

/-- The sum of parts `lam.sum` of any even partition `lam` is even. -/
theorem even_sum_of_isEvenPartition {lam : List ℕ} (hlam : IsEvenPartition lam) :
    Even lam.sum := by
  suffices h : ∀ n : ℕ, ∀ l : List ℕ, l.length ≤ n → IsEvenPartition l → Even l.sum from
    h lam.length lam le_rfl hlam
  intro n
  induction n with
  | zero =>
    intro l hl _
    rcases l with _ | _
    · simp
    · simp at hl
  | succ n ih =>
    intro l hl hlev
    rcases isEvenPartition_cases hlev with rfl | ⟨a, rest, _, _, hrest, rfl⟩
    · simp
    · have ih' := ih rest (by simp at hl; omega) hrest
      obtain ⟨t, ht⟩ := ih'
      refine ⟨a + t, ?_⟩
      simp only [List.sum_cons]
      omega

/-- Recursive `Fin.snoc` identity for seed degrees under prepending an equal pair `a :: a :: rest`.
-/
theorem partitionSeedDeg_cons_cons (a : ℕ) (rest : List ℕ) :
    partitionSeedDeg (a :: a :: rest) =
      Fin.snoc (α := fun _ ↦ ℕ)
        (Fin.snoc (α := fun _ ↦ ℕ) (partitionSeedDeg rest) (a + rest.length))
        (a + rest.length + 1) := by
  ext j
  rw [partitionSeedDeg_def]
  rcases Nat.lt_trichotomy j.val rest.length with hlt | heq | hgt
  · have h1 : j = Fin.castSucc (Fin.castSucc ⟨j.val, hlt⟩) := Fin.ext rfl
    have hrev : (a :: a :: rest).reverse[j.val]'(by simp) =
        rest.reverse[j.val]'(by simp only [List.length_reverse]; exact hlt) := by
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [List.getElem_append_left (by simp only [List.length_reverse]; exact hlt)]
    rw [hrev]
    conv_rhs => rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc, partitionSeedDeg_def]
  · have h1 : j = Fin.castSucc (Fin.last rest.length) := Fin.ext heq
    have hrev : (a :: a :: rest).reverse[j.val]'(by simp) = a := by
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      have hlen : rest.reverse.length ≤ j.val := by simp [heq]
      rw [List.getElem_append_right hlen]
      simp [heq]
    rw [hrev, heq]
    conv_rhs => rw [h1, Fin.snoc_castSucc, Fin.snoc_last]
  · have hlast : j.val = rest.length + 1 := by
      have hj := j.isLt
      simp at hj
      omega
    have h1 : j = Fin.last (rest.length + 1) := Fin.ext hlast
    have hrev : (a :: a :: rest).reverse[j.val]'(by simp) = a := by
      simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
      have hlen : rest.reverse.length ≤ j.val := by simp [hlast]
      rw [List.getElem_append_right hlen]
      simp [hlast]
    rw [hrev, hlast]
    conv_rhs => rw [h1, Fin.snoc_last]
    ring

/-- Every seed degree of `rest` lies strictly below `a + rest.length` whenever all parts of `rest`
are bounded by `a`. -/
theorem partitionSeedDeg_lt_add_length {a : ℕ} {rest : List ℕ}
    (hle : ∀ x ∈ rest, x ≤ a) (j : Fin rest.length) :
    partitionSeedDeg rest j < a + rest.length := by
  rw [partitionSeedDeg_def]
  have hmem : rest.reverse[j.val]'(by simp) ∈ rest :=
    List.mem_reverse.mp (List.getElem_mem _)
  have hxa := hle _ hmem
  have hj := j.isLt
  omega

private lemma prod_sub_partitionSeedDeg_pos {lam : List ℕ} (hlam : IsEvenPartition lam)
    {m : ℕ} (hm : m ∉ Set.range (partitionSeedDeg lam)) :
    0 < ∏ j : Fin lam.length, ((m : ℝ) - partitionSeedDeg lam j) := by
  suffices h : ∀ n : ℕ, ∀ l : List ℕ, l.length ≤ n → IsEvenPartition l →
      ∀ m : ℕ, m ∉ Set.range (partitionSeedDeg l) →
        0 < ∏ j : Fin l.length, ((m : ℝ) - partitionSeedDeg l j) from
    h lam.length lam le_rfl hlam m hm
  intro n
  induction n with
  | zero =>
    intro l hl _ _ _
    rcases l with _ | _
    · simp
    · simp at hl
  | succ n ih =>
    intro l hl hlev m hm_not
    rcases isEvenPartition_cases hlev with rfl | ⟨a, rest, _, _, hrest, rfl⟩
    · simp
    · have hseed := partitionSeedDeg_cons_cons a rest
      let u := a + rest.length
      have hnot_rest : m ∉ Set.range (partitionSeedDeg rest) := by
        rintro ⟨j, hj⟩
        apply hm_not
        refine ⟨j.castSucc.castSucc, ?_⟩
        simpa [hseed] using hj
      have hm_ne_u : m ≠ u := by
        intro heq
        apply hm_not
        refine ⟨Fin.castSucc (Fin.last rest.length), ?_⟩
        simp [hseed, u, heq]
      have hm_ne_u1 : m ≠ u + 1 := by
        intro heq
        apply hm_not
        refine ⟨Fin.last (rest.length + 1), ?_⟩
        simp [hseed, u, heq]
      have hih := ih rest (by simp at hl; omega) hrest m hnot_rest
      have hprod :
          ∏ j : Fin (a :: a :: rest).length,
            ((m : ℝ) - partitionSeedDeg (a :: a :: rest) j) =
            (∏ j : Fin rest.length, ((m : ℝ) - partitionSeedDeg rest j)) *
              (((m : ℝ) - u) * ((m : ℝ) - (u + 1))) := by
        have hstep1 :
            ∏ j : Fin (rest.length + 1 + 1), ((m : ℝ) - partitionSeedDeg (a :: a :: rest) j) =
              (∏ j : Fin (rest.length + 1),
                ((m : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) (partitionSeedDeg rest) u j)) *
                ((m : ℝ) - (u + 1)) := by
          rw [Fin.prod_univ_castSucc]
          congr 1
          · refine Finset.prod_congr rfl fun j _ ↦ ?_
            simp [hseed, u]
          · simp [hseed, u]
        change (∏ j : Fin (rest.length + 1 + 1),
            ((m : ℝ) - partitionSeedDeg (a :: a :: rest) j)) = _
        rw [hstep1, Fin.prod_univ_castSucc]
        have hsub :
            (∏ i : Fin rest.length,
              ((m : ℝ) - Fin.snoc (α := fun _ ↦ ℕ) (partitionSeedDeg rest) u i.castSucc)) =
              ∏ i : Fin rest.length, ((m : ℝ) - partitionSeedDeg rest i) :=
          Finset.prod_congr rfl fun j _ ↦ by simp
        rw [hsub]
        simp only [Fin.snoc_last]
        ring
      rw [hprod]
      have hpair_pos : 0 < ((m : ℝ) - u) * ((m : ℝ) - (u + 1)) := by
        rcases lt_or_gt_of_ne hm_ne_u with hlt | hgt
        · have h1 : (m : ℝ) - u < 0 := by
            have : (m : ℝ) < u := by exact_mod_cast hlt
            linarith
          have h2 : (m : ℝ) - (u + 1) < 0 := by
            have : (m : ℝ) < u + 1 := by exact_mod_cast (lt_trans hlt (Nat.lt_succ_self u))
            linarith
          exact mul_pos_of_neg_of_neg h1 h2
        · have hge : u + 1 < m := by omega
          have h1 : 0 < (m : ℝ) - u := by
            have : (u : ℝ) < m := by exact_mod_cast hgt
            linarith
          have h2 : 0 < (m : ℝ) - (u + 1) := by
            have : (u : ℝ) + 1 < m := by exact_mod_cast hge
            linarith
          exact mul_pos h1 h2
      exact mul_pos hih hpair_pos

private lemma even_card_filter_seed_lt {lam : List ℕ} (hlam : IsEvenPartition lam)
    {m : ℕ} (hm : m ∉ Set.range (partitionSeedDeg lam)) :
    Even (Finset.univ.filter fun j : Fin lam.length ↦ partitionSeedDeg lam j < m).card := by
  suffices h : ∀ n : ℕ, ∀ l : List ℕ, l.length ≤ n → IsEvenPartition l →
      ∀ m : ℕ, m ∉ Set.range (partitionSeedDeg l) →
        Even (Finset.univ.filter fun j : Fin l.length ↦ partitionSeedDeg l j < m).card from
    h lam.length lam le_rfl hlam m hm
  intro n
  induction n with
  | zero =>
    intro l hl _ _ _
    rcases l with _ | _
    · simp
    · simp at hl
  | succ n ih =>
    intro l hl hlev m hm_not
    rcases isEvenPartition_cases hlev with rfl | ⟨a, rest, _, _, hrest, rfl⟩
    · simp
    · have hseed := partitionSeedDeg_cons_cons a rest
      let u := a + rest.length
      have hnot_rest : m ∉ Set.range (partitionSeedDeg rest) := by
        rintro ⟨j, hj⟩
        apply hm_not
        refine ⟨j.castSucc.castSucc, ?_⟩
        simpa [hseed] using hj
      have hm_ne_u : m ≠ u := by
        intro heq
        apply hm_not
        refine ⟨Fin.castSucc (Fin.last rest.length), ?_⟩
        simp [hseed, u, heq]
      have hm_ne_u1 : m ≠ u + 1 := by
        intro heq
        apply hm_not
        refine ⟨Fin.last (rest.length + 1), ?_⟩
        simp [hseed, u, heq]
      have hih := ih rest (by simp at hl; omega) hrest m hnot_rest
      have hcard_eq : ∀ {N : ℕ} (p : Fin N → Prop) [DecidablePred p],
          (Finset.univ.filter p).card = ∑ j : Fin N, if p j then 1 else 0 :=
        fun p ↦ Finset.card_filter p Finset.univ
      rw [hcard_eq] at hih ⊢
      have hsum :
          (∑ j : Fin (a :: a :: rest).length,
            if partitionSeedDeg (a :: a :: rest) j < m then 1 else 0) =
            (∑ j : Fin rest.length, if partitionSeedDeg rest j < m then 1 else 0) +
              ((if u < m then 1 else 0) + (if u + 1 < m then 1 else 0)) := by
        have hstep1 :
            (∑ j : Fin (rest.length + 1 + 1),
              if partitionSeedDeg (a :: a :: rest) j < m then 1 else 0) =
              (∑ j : Fin (rest.length + 1),
                if Fin.snoc (α := fun _ ↦ ℕ) (partitionSeedDeg rest) u j < m then 1 else 0) +
                (if u + 1 < m then 1 else 0) := by
          rw [Fin.sum_univ_castSucc]
          congr 1
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [hseed, u]
          · simp [hseed, u]
        change (∑ j : Fin (rest.length + 1 + 1),
            if partitionSeedDeg (a :: a :: rest) j < m then 1 else 0) = _
        rw [hstep1, Fin.sum_univ_castSucc]
        have hsub :
            (∑ i : Fin rest.length,
              if Fin.snoc (α := fun _ ↦ ℕ) (partitionSeedDeg rest) u i.castSucc < m
              then 1 else 0) =
              ∑ i : Fin rest.length, if partitionSeedDeg rest i < m then 1 else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by simp
        rw [hsub]
        simp only [Fin.snoc_last]
        omega
      rw [hsum]
      have hpair_ev : Even ((if u < m then 1 else 0) + (if u + 1 < m then 1 else 0)) := by
        rcases lt_or_gt_of_ne hm_ne_u with hlt | hgt
        · have h1 : ¬ u < m := by omega
          have h2 : ¬ u + 1 < m := by omega
          simp [h1, h2]
        · have h2 : u + 1 < m := by omega
          simp [hgt, h2]
      exact hih.add hpair_ev

/-- For any even partition `lam` and non-seed degree `m`, the non-seed index count
`K = #{k < m | k ∉ range (partitionSeedDeg lam)}` satisfies
`K ≤ (exceptionalHermitePolyBySeedR lam m).natDegree` and
`Even ((exceptionalHermitePolyBySeedR lam m).natDegree - K)`. -/
theorem even_natDegree_sub_nonSeed_count {lam : List ℕ} (hlam : IsEvenPartition lam)
    {m : ℕ} (hm : m ∉ Set.range (partitionSeedDeg lam)) :
    let K := ((Finset.range m).filter (fun k ↦ k ∉ Set.range (partitionSeedDeg lam))).card
    K ≤ (exceptionalHermitePolyBySeedR lam m).natDegree ∧
      Even ((exceptionalHermitePolyBySeedR lam m).natDegree - K) := by
  classical
  have hlam' := (isEvenPartition_iff lam).mp hlam
  dsimp only
  let K := ((Finset.range m).filter (fun k ↦ k ∉ Set.range (partitionSeedDeg lam))).card
  let S_seed := (Finset.range m).filter (fun k ↦ k ∈ Set.range (partitionSeedDeg lam))
  have hm_split : m = S_seed.card + K := by
    have hdisj : Disjoint S_seed
        ((Finset.range m).filter (fun k ↦ k ∉ Set.range (partitionSeedDeg lam))) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    have hunion : S_seed ∪
        (Finset.range m).filter (fun k ↦ k ∉ Set.range (partitionSeedDeg lam)) =
        Finset.range m := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, S_seed]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hbij : S_seed.card =
      (Finset.univ.filter fun j : Fin lam.length ↦ partitionSeedDeg lam j < m).card := by
    refine (Finset.card_nbij (fun j ↦ partitionSeedDeg lam j) ?_ ?_ ?_).symm
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, S_seed]
      exact ⟨hj, j, rfl⟩
    · intro i _ j _ hij
      exact injective_partitionSeedDeg hlam'.1 hij
    · intro k hk
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, S_seed] at hk
      obtain ⟨j, rfl⟩ := hk.2
      exact ⟨j, by simpa using hk.1, rfl⟩
  have hev_seed : Even S_seed.card := by
    rw [hbij]
    exact even_card_filter_seed_lt hlam hm
  have hdeg : (exceptionalHermitePolyBySeedR lam m).natDegree = lam.sum + m - lam.length :=
    natDegree_exceptionalHermitePolyBySeedR hlam'.1 hm
  have hlen : lam.length ≤ lam.sum := length_le_sum_of_isDecreasingPartition hlam'.1
  have hKm : K ≤ m := by omega
  have hKle : K ≤ lam.sum + m - lam.length := by omega
  have hev_sum : Even (lam.sum - lam.length) := by
    obtain ⟨a, ha⟩ := even_sum_of_isEvenPartition hlam
    obtain ⟨b, hb⟩ := hlam'.2.1
    exact ⟨a - b, by omega⟩
  have hev_mK : Even (m - K) := by
    rwa [show m - K = S_seed.card by omega]
  refine ⟨by rw [hdeg]; exact hKle, ?_⟩
  rw [hdeg, show lam.sum + m - lam.length - K = (lam.sum - lam.length) + (m - K) by omega]
  exact hev_sum.add hev_mK

private lemma wronskian_physicistsHermiteR_leadingCoeff {s : ℕ} {d : Fin s → ℕ}
    (hd : Function.Injective d) :
    let W := (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
      (fun i ↦ physicistsHermiteR (d i))
    W ≠ 0 ∧
      W.leadingCoeff =
        (∏ l : Fin s, (2 : ℝ) ^ d l) * (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
  dsimp only
  let g : Fin s → ℝ[X] := fun i ↦ physicistsHermiteR (d i)
  let W := (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian g
  have hcoeff (k : ℕ) (p : ℝ[X]) (n : ℕ) :
      (X ^ k * derivative^[k] p).coeff n = (n.descFactorial k : ℝ) * p.coeff n := by
    rw [coeff_X_pow_mul']
    split_ifs with h
    · rw [coeff_iterate_derivative, Nat.sub_add_cancel h, nsmul_eq_mul]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, zero_mul]
  let A : Matrix (Fin s) (Fin s) ℝ[X] :=
    Matrix.of fun k l ↦ X ^ (k : ℕ) * derivative^[k] (g l)
  have hdeg (k l : Fin s) : (A k l).natDegree ≤ d l :=
    natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      have hn' : (g l).natDegree < n := by rwa [natDegree_physicistsHermiteR]
      simp [A, hcoeff, coeff_eq_zero_of_natDegree_lt hn']
  have hA_deg : A.det.natDegree ≤ ∑ l : Fin s, d l := by
    rw [Matrix.det_apply]
    refine (natDegree_sum_le _ _).trans (Finset.sup_le fun σ _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [Units.smul_def, zsmul_eq_mul, ← C_eq_intCast]
    refine (natDegree_C_mul_le _ _).trans ?_
    exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hdeg (σ i) i)
  have htop_coeff : A.det.coeff (∑ l : Fin s, d l) =
      (∏ l : Fin s, (2 : ℝ) ^ d l) * (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
    rw [Matrix.coeff_det_sum_eq_of_natDegree_le A d hdeg]
    have hvan : (Matrix.of fun k l : Fin s ↦
          (descPochhammer ℝ (k : ℕ)).eval (d l : ℝ)).det =
        (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
      rw [Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
        (fun l ↦ (d l : ℝ)) (fun j ↦ descPochhammer ℝ (j : ℕ))
        (fun j ↦ descPochhammer_natDegree ℝ (j : ℕ)) (fun j ↦ monic_descPochhammer ℝ (j : ℕ)),
        ← Matrix.det_transpose]
      congr 1
    rw [← hvan, ← Matrix.det_mul_row]
    congr 1
    ext k l
    have hgl : (g l).coeff (d l) = (2 : ℝ) ^ d l := by
      have hlc : (g l).leadingCoeff = (2 : ℝ) ^ d l := by simp [g]
      rw [leadingCoeff, natDegree_physicistsHermiteR] at hlc
      exact hlc
    simp only [A, Matrix.of_apply, hcoeff, descPochhammer_eval_eq_descFactorial, hgl]
    ring
  have hvan_ne : (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (Nat.cast_injective.comp hd)
  have hcoeff_ne : A.det.coeff (∑ l : Fin s, d l) ≠ 0 := by
    rw [htop_coeff]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ two_ne_zero) hvan_ne
  have hAdet_ne : A.det ≠ 0 := fun h0 ↦ hcoeff_ne (by simp [h0])
  have hAdet_deg : A.det.natDegree = ∑ l : Fin s, d l :=
    le_antisymm hA_deg (le_natDegree_of_ne_zero hcoeff_ne)
  have hAdet_lc : A.det.leadingCoeff =
      (∏ l : Fin s, (2 : ℝ) ^ d l) * (Matrix.vandermonde (fun l ↦ (d l : ℝ))).det := by
    rw [leadingCoeff, hAdet_deg, htop_coeff]
  have hprodX : (∏ k : Fin s, (X : ℝ[X]) ^ (k : ℕ)) = X ^ ∑ k : Fin s, (k : ℕ) := by
    simp [Finset.prod_pow_eq_pow_sum]
  have hA_eq : A.det = X ^ (∑ k : Fin s, (k : ℕ)) * W := by
    dsimp only [W]
    rw [← hprodX, Derivation.wronskian_def, ← Matrix.det_mul_column]
    simp [A, coe_derivative']
  have hW_ne : W ≠ 0 := fun h0 ↦ hAdet_ne (by rw [hA_eq, h0, mul_zero])
  refine ⟨hW_ne, ?_⟩
  rw [← hAdet_lc, hA_eq, leadingCoeff_mul, leadingCoeff_X_pow, one_mul]

private lemma wronskian_int_map_real'' {m : ℕ} (g : Fin m → ℤ[X]) :
    ((derivative' : Derivation ℤ ℤ[X] ℤ[X]).wronskian g).map (Int.castRingHom ℝ) =
      (derivative' : Derivation ℝ ℝ[X] ℝ[X]).wronskian
        (fun j ↦ (g j).map (Int.castRingHom ℝ)) := by
  rw [Derivation.wronskian_def, Derivation.wronskian_def, ← coe_mapRingHom, RingHom.map_det]
  congr 1; ext i j
  simp [Matrix.map, coe_mapRingHom, coe_derivative', iterate_derivative_map]

private lemma det_vandermonde_snoc_pos {r : ℕ} {f : Fin r → ℝ} {m : ℝ}
    (hf : StrictMono f) (hm : 0 < ∏ k : Fin r, (m - f k)) :
    0 < (Matrix.vandermonde (Fin.snoc (α := fun _ ↦ ℝ) f m)).det := by
  rw [Matrix.det_vandermonde, Fin.prod_univ_castSucc]
  have hlast_empty : Finset.Ioi (Fin.last r) = ∅ := by
    ext j
    simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
    exact Fin.le_last j
  rw [hlast_empty, Finset.prod_empty, mul_one]
  have hsplit : ∀ i : Fin r,
      (∏ j ∈ Finset.Ioi i.castSucc,
        (Fin.snoc (α := fun _ ↦ ℝ) f m j - Fin.snoc (α := fun _ ↦ ℝ) f m i.castSucc)) =
        (m - f i) * ∏ l ∈ Finset.Ioi i, (f l - f i) := fun i ↦ by
    have hset : Finset.Ioi i.castSucc =
        insert (Fin.last r) (Finset.image Fin.castSucc (Finset.Ioi i)) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_image]
      refine Fin.lastCases (by simp) (fun l ↦ ?_) j
      simp [Fin.castSucc_lt_castSucc_iff]
    rw [hset, Finset.prod_insert]
    · simp only [Fin.snoc_last, Fin.snoc_castSucc]
      congr 1
      rw [Finset.prod_image (fun a _ b _ h ↦ Fin.castSucc_injective r h)]
      exact Finset.prod_congr rfl fun l _ ↦ by simp
    · simp
  simp_rw [hsplit]
  rw [Finset.prod_mul_distrib]
  refine mul_pos hm (Finset.prod_pos fun i _ ↦ Finset.prod_pos fun l hl ↦ ?_)
  exact sub_pos.mpr (hf (Finset.mem_Ioi.mp hl))

/-- Strict positivity of the leading coefficient of `exceptionalHermitePolyBySeedR lam m` for
every even partition `lam` and every non-seed degree `m`. -/
theorem leadingCoeff_exceptionalHermitePolyBySeedR_pos_of_isEvenPartition
    {lam : List ℕ} (hlam : IsEvenPartition lam) {m : ℕ}
    (hm : m ∉ Set.range (partitionSeedDeg lam)) :
    0 < (exceptionalHermitePolyBySeedR lam m).leadingCoeff := by
  have hdec := ((isEvenPartition_iff lam).mp hlam).1
  let d : Fin (lam.length + 1) → ℕ := Fin.snoc (α := fun _ ↦ ℕ) (partitionSeedDeg lam) m
  have hd_inj : Function.Injective d := by
    intro a b hab
    refine Fin.lastCases (fun b hab ↦ ?_) (fun i b hab ↦ ?_) a b hab
    · refine Fin.lastCases (fun _ ↦ rfl) (fun j hab ↦ ?_) b hab
      exact absurd ⟨j, by simpa [d] using hab.symm⟩ hm
    · refine Fin.lastCases (fun hab ↦ ?_) (fun j hab ↦ ?_) b hab
      · exact absurd ⟨i, by simpa [d] using hab⟩ hm
      · exact congrArg Fin.castSucc
          (injective_partitionSeedDeg hdec (by simpa [d] using hab))
  have hprops := (wronskian_physicistsHermiteR_leadingCoeff hd_inj).2
  rw [exceptionalHermitePolyBySeedR_def, exceptionalHermitePolyBySeed_def, wronskian_int_map_real'']
  have hfun : (fun j : Fin (lam.length + 1) ↦
        (Fin.snoc (α := fun _ ↦ ℤ[X]) (physicistsHermiteTuple lam) (physicistsHermite m) j).map
          (Int.castRingHom ℝ)) =
      fun j ↦ physicistsHermiteR (d j) := _root_.funext fun j ↦
    Fin.lastCases (by simp [d, physicistsHermiteR_def])
      (fun i ↦ by simp [d, physicistsHermiteR_def]) j
  rw [hfun, hprops]
  have hvan : (fun l : Fin (lam.length + 1) ↦ (d l : ℝ)) =
      Fin.snoc (α := fun _ ↦ ℝ) (fun i : Fin lam.length ↦ (partitionSeedDeg lam i : ℝ))
        (m : ℝ) := by
    ext l
    refine Fin.lastCases (by simp [d]) (fun i ↦ by simp [d]) l
  rw [hvan]
  refine mul_pos (Finset.prod_pos fun _ _ ↦ by positivity) ?_
  exact det_vandermonde_snoc_pos
    (fun i j hij ↦ Nat.cast_lt.mpr (strictMono_partitionSeedDeg hdec hij))
    (prod_sub_partitionSeedDeg_pos hlam hm)

end EvenPartitionAlgebra

/-! ### 2. Simple Real Roots, Remainder Factorization, and Root-Interval Signs -/

section SimpleRootsAndSigns

private lemma contDiff_exp_neg_half_sq'' : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) :=
  Real.contDiff_exp.comp (((contDiff_id.pow 2).neg).div_const 2)

private lemma contDiff_poly_eval'' (p : ℝ[X]) : ContDiff ℝ ⊤ (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) = fun t ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
      p.coeff i * t ^ i from _root_.funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma continuous_darbouxPotential_denomPolyR' {lam : List ℕ}
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) :
    Continuous (ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
      (fun t ↦ (exceptionalHermiteDenomPolyR lam).eval t)) := by
  let H := exceptionalHermiteDenomPolyR lam
  have hH_cd : ContDiff ℝ ⊤ (fun t : ℝ ↦ H.eval t) := contDiff_poly_eval'' H
  have hdH : deriv (fun t : ℝ ↦ H.eval t) = fun t ↦ H.derivative.eval t :=
    _root_.funext fun t ↦ (H.hasDerivAt t).deriv
  have hddH : deriv (deriv (fun t : ℝ ↦ H.eval t)) = fun t ↦ H.derivative.derivative.eval t := by
    rw [hdH]
    exact _root_.funext fun t ↦ (H.derivative.hasDerivAt t).deriv
  have heq : ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ)) (fun t ↦ H.eval t) =
      fun x ↦ x ^ 2 + 2 * (lam.length : ℝ) -
        2 * ((H.derivative.derivative.eval x * H.eval x - (H.derivative.eval x) ^ 2) /
          (H.eval x) ^ 2) := by
    ext x
    rw [ODE.darbouxPotential_def, ODE.deriv_deriv_log_abs (hH_cd.contDiffAt.of_le le_top) (hH x),
      hddH, hdH]
  rw [heq]
  have hc0 : Continuous (fun x : ℝ ↦ H.eval x) := hH_cd.continuous
  have hc1 : Continuous (fun x : ℝ ↦ H.derivative.eval x) :=
    (contDiff_poly_eval'' _).continuous
  have hc2 : Continuous (fun x : ℝ ↦ H.derivative.derivative.eval x) :=
    (contDiff_poly_eval'' _).continuous
  exact ((continuous_pow 2).add continuous_const).sub
    (continuous_const.mul (((hc2.mul hc0).sub (hc1.pow 2)).div (hc0.pow 2)
      (fun x ↦ pow_ne_zero 2 (hH x))))

/-- First-order Sturm–Liouville formulation of the Darboux-transformed harmonic-oscillator
eigenvalue equation for `exceptionalHermiteEigen lam m` on `S : Set ℝ`. -/
theorem isSturmLiouvilleSolOn_exceptionalHermiteEigen {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0) (m : ℕ) (S : Set ℝ) :
    let U := ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
      (fun t ↦ (exceptionalHermiteDenomPolyR lam).eval t)
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ 2 * (m : ℝ) + 1 - U t)
      (exceptionalHermiteEigen lam m) (deriv (exceptionalHermiteEigen lam m)) S := by
  dsimp only
  let U := ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
    (fun t ↦ (exceptionalHermiteDenomPolyR lam).eval t)
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t _
  have hφ : ContDiff ℝ ∞ (exceptionalHermiteEigen lam m) := contDiff_exceptionalHermiteEigen hH m
  have hφ1 : Differentiable ℝ (exceptionalHermiteEigen lam m) := hφ.differentiable (by simp)
  have hφ2 : Differentiable ℝ (deriv (exceptionalHermiteEigen lam m)) :=
    (contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp)
  have heig := schrodingerOp_exceptionalHermiteEigen hlam m (hH t)
  rw [ODE.schrodingerOp_def] at heig
  refine ⟨zero_lt_one, ?_, ?_⟩
  · simpa only [div_one] using (hφ1 t).hasDerivAt.hasDerivWithinAt
  · refine (hφ2 t).hasDerivAt.hasDerivWithinAt.congr_deriv ?_
    change deriv (deriv (exceptionalHermiteEigen lam m)) t = -((2 * (m : ℝ) + 1 - U t) *
      exceptionalHermiteEigen lam m t)
    linarith

private lemma exists_mem_Icc_exceptionalHermiteEigen_ne_zero {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {m : ℕ} (hm : m ∉ Set.range (partitionSeedDeg lam)) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Icc a b, exceptionalHermiteEigen lam m t ≠ 0 := by
  let P := exceptionalHermitePolyBySeedR lam m
  have hP_ne : P ≠ 0 := exceptionalHermitePolyBySeedR_ne_zero hlam hm
  have hinf : (Icc a b \ (P.roots.toFinset : Set ℝ)).Infinite :=
    (Icc_infinite hab).sdiff P.roots.toFinset.finite_toSet
  obtain ⟨t, ht_icc, ht_not⟩ := hinf.nonempty
  have hPt : P.eval t ≠ 0 := fun h0 ↦
    ht_not (Multiset.mem_toFinset.mpr ((mem_roots hP_ne).mpr h0))
  refine ⟨t, ht_icc, ?_⟩
  rw [exceptionalHermiteEigen_def]
  exact div_ne_zero (mul_ne_zero (Real.exp_ne_zero _) hPt) (hH t)

/-- Zero simplicity of real roots of `exceptionalHermitePolyBySeedR lam m` when `H_λ^ℝ` does not
vanish on `ℝ` and `m` is not a seed degree. -/
theorem exceptionalHermitePolyBySeedR_derivative_ne_zero_of_root {lam : List ℕ}
    (hlam : IsDecreasingPartition lam)
    (hH : ∀ x : ℝ, (exceptionalHermiteDenomPolyR lam).eval x ≠ 0)
    {m : ℕ} (hm : m ∉ Set.range (partitionSeedDeg lam))
    {r : ℝ} (hr : (exceptionalHermitePolyBySeedR lam m).eval r = 0) :
    (exceptionalHermitePolyBySeedR lam m).derivative.eval r ≠ 0 := by
  let U := ODE.darbouxPotential (fun t ↦ t ^ 2 + 2 * (lam.length : ℝ))
    (fun t ↦ (exceptionalHermiteDenomPolyR lam).eval t)
  have hU : Continuous U := continuous_darbouxPotential_denomPolyR' hH
  have hsl := isSturmLiouvilleSolOn_exceptionalHermiteEigen hlam hH m (Icc (r - 1) (r + 1))
  have hne := exists_mem_Icc_exceptionalHermiteEigen_ne_zero hlam hH hm
    (by linarith : r - 1 < r + 1)
  have hφ0 : exceptionalHermiteEigen lam m r = 0 := by
    simp [exceptionalHermiteEigen_def, hr]
  have hd_ne : deriv (exceptionalHermiteEigen lam m) r ≠ 0 :=
    ODE.quasiDeriv_ne_zero_of_eq_zero continuousOn_const (continuous_const.sub hU).continuousOn
      hsl hne ⟨by linarith, by linarith⟩ hφ0
  let c : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2) / (exceptionalHermiteDenomPolyR lam).eval t
  have hc_diff : DifferentiableAt ℝ c r :=
    ((contDiff_exp_neg_half_sq''.differentiable (by simp) r).div
      ((contDiff_poly_eval'' _).differentiable (by simp) r) (hH r))
  have hfn : exceptionalHermiteEigen lam m =
      fun t ↦ c t * (exceptionalHermitePolyBySeedR lam m).eval t :=
    _root_.funext fun t ↦ by simp [exceptionalHermiteEigen_def, c]; ring
  have hderiv_eq : deriv (exceptionalHermiteEigen lam m) r =
      c r * (exceptionalHermitePolyBySeedR lam m).derivative.eval r := by
    rw [hfn, (hc_diff.hasDerivAt.fun_mul
      ((exceptionalHermitePolyBySeedR lam m).hasDerivAt r)).deriv, hr, mul_zero, zero_add]
  intro hder0
  exact hd_ne (by rw [hderiv_eq, hder0, mul_zero])

private lemma prod_X_sub_C_dvd_of_roots {R : Type*} [CommRing R] [IsDomain R]
    {P : R[X]} : ∀ S : Finset R, (∀ r ∈ S, P.IsRoot r) → (∏ r ∈ S, (X - C r)) ∣ P := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert r S hr_not ih =>
    intro hroots
    have hdiv : (∏ a ∈ S, (X - C a)) ∣ P :=
      ih fun a ha ↦ hroots a (Finset.mem_insert_of_mem ha)
    obtain ⟨Q, hQ⟩ := hdiv
    have hQr : Q.IsRoot r := by
      have hPr : P.eval r = 0 := hroots r (Finset.mem_insert_self r S)
      rw [hQ, eval_mul, eval_prod] at hPr
      have hprod_ne : (∏ a ∈ S, (X - C a).eval r) ≠ 0 := by
        refine Finset.prod_ne_zero_iff.mpr fun a ha ↦ ?_
        simp only [eval_sub, eval_X, eval_C]
        exact sub_ne_zero.mpr fun heq ↦ hr_not (heq ▸ ha)
      exact (mul_eq_zero.mp hPr).resolve_left hprod_ne
    obtain ⟨Q', hQ'⟩ := dvd_iff_isRoot.mpr hQr
    rw [Finset.prod_insert hr_not]
    refine ⟨Q', ?_⟩
    rw [hQ, hQ']
    ring

/-- Factorization of a real polynomial `P ≠ 0` with positive leading coefficient and simple real
roots into `(∏ r ∈ P.roots.toFinset, (X - C r)) * R`, where `R` is strictly positive everywhere on
`ℝ` and has even degree. -/
theorem eq_prod_roots_mul_pos_of_simple {P : ℝ[X]} (hP_ne : P ≠ 0)
    (hlc : 0 < P.leadingCoeff) (hsimple : ∀ r : ℝ, P.eval r = 0 → P.derivative.eval r ≠ 0) :
    let Z := P.roots.toFinset
    let L := ∏ r ∈ Z, (X - C r)
    let R := P /ₘ L
    P = L * R ∧ P.natDegree = Z.card + R.natDegree ∧
      (∀ x : ℝ, 0 < R.eval x) ∧ Even R.natDegree := by
  classical
  intro Z L R
  have hcount : ∀ r ∈ Z, P.roots.count r = 1 := by
    intro r hr
    have hr_root : P.IsRoot r := (mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hr)
    let Q := P /ₘ (X - C r)
    have hPQ : (X - C r) * Q = P := mul_divByMonic_eq_iff_isRoot.mpr hr_root
    have hderiv : P.derivative = Q + (X - C r) * Q.derivative := by
      have hd := congrArg derivative hPQ.symm
      rw [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul] at hd
      exact hd
    have hQr_ne : Q.eval r ≠ 0 := by
      have hev := congrArg (eval r) hderiv
      simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at hev
      rw [← hev]
      exact hsimple r hr_root
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hP_ne (by rw [← hPQ, h0, mul_zero])
    have hr_notQ : r ∉ Q.roots := fun hmem ↦ hQr_ne ((mem_roots hQ_ne).mp hmem)
    rw [← hPQ, roots_mul (mul_ne_zero (monic_X_sub_C r).ne_zero hQ_ne),
      roots_X_sub_C, Multiset.singleton_add, Multiset.count_cons_self,
      Multiset.count_eq_zero_of_notMem hr_notQ]
  have hroots_eq : P.roots = Z.val := by
    ext r
    by_cases hr : r ∈ Z
    · rw [hcount r hr, Multiset.count_eq_one_of_mem Z.nodup (Finset.mem_val.mpr hr)]
    · have hnot : r ∉ P.roots := fun hmem ↦ hr (Multiset.mem_toFinset.mpr hmem)
      rw [Multiset.count_eq_zero_of_notMem hnot,
        Multiset.count_eq_zero_of_notMem (by simpa [Z] using hr)]
  have hLdvd : L ∣ P := prod_X_sub_C_dvd_of_roots Z fun r hr ↦
    (mem_roots hP_ne).mp (Multiset.mem_toFinset.mp hr)
  have hLmonic : L.Monic := monic_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r
  have hPLR : P = L * R := by
    have hrem : P %ₘ L = 0 := (modByMonic_eq_zero_iff_dvd hLmonic).mpr hLdvd
    have hdiv := modByMonic_add_div P L
    rw [hrem, zero_add] at hdiv
    exact hdiv.symm
  have hR_ne : R ≠ 0 := fun h0 ↦ hP_ne (by rw [hPLR, h0, mul_zero])
  have hL_deg : L.natDegree = Z.card := by
    rw [natDegree_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C r]
    simp
  have hdeg : P.natDegree = Z.card + R.natDegree := by
    rw [hPLR, natDegree_mul hLmonic.ne_zero hR_ne, hL_deg]
  have hR_lc : R.leadingCoeff = P.leadingCoeff := by
    rw [hPLR, leadingCoeff_mul, hLmonic.leadingCoeff, one_mul]
  have hR_roots : R.roots = 0 := by
    have h1 := hroots_eq
    rw [hPLR, roots_mul (mul_ne_zero hLmonic.ne_zero hR_ne), roots_prod_X_sub_C] at h1
    have h2 : R.roots + Z.val = 0 + Z.val := by simpa [add_comm] using h1.symm
    exact add_right_cancel h2
  have hR_no_roots : ∀ y : ℝ, ¬ R.IsRoot y := fun y hy ↦ by
    have := (mem_roots hR_ne).mpr hy
    simp [hR_roots] at this
  have hR_pos : ∀ x : ℝ, 0 < R.eval x := fun x ↦
    zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg (fun y hy ↦ (hR_no_roots y hy).elim)
      (hR_lc ▸ hlc.le)
  have hR_even : Even R.natDegree := by
    have h0 := zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg (x := 0)
      (fun y hy ↦ (hR_no_roots y hy).elim) (hR_lc ▸ hlc.le)
    rcases R.natDegree.even_or_odd with hev | hodd
    · exact hev
    · exfalso
      rw [Int.negOnePow_odd _ (by simpa using hodd)] at h0
      have h0' : R.eval 0 < 0 := by simpa using h0
      exact absurd (hR_pos 0) h0'.not_gt
  exact ⟨hPLR, hdeg, hR_pos, hR_even⟩

private lemma prod_sub_orderEmb_sign {K : ℕ} {z : Fin K → ℝ}
    (i₀ : ℕ) (hi₀ : i₀ ≤ K) {x : ℝ}
    (hlt : ∀ i : Fin K, i.val < i₀ → z i < x)
    (hgt : ∀ i : Fin K, i₀ ≤ i.val → x < z i) :
    0 < (-1 : ℝ) ^ (K - i₀) * ∏ i : Fin K, (x - z i) := by
  have hcard : (Finset.univ.filter fun i : Fin K ↦ i₀ ≤ i.val).card = K - i₀ := by
    refine (Finset.card_nbij (fun i : Fin K ↦ i.val - i₀) ?_ ?_ ?_).trans
      (Finset.card_range _)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro i hi j hj heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨⟨k + i₀, by omega⟩, by simp, by simp⟩
  have hcard' : (Finset.univ.filter fun i : Fin K ↦ ¬i.val < i₀).card = K - i₀ := by
    simpa only [not_lt] using hcard
  have heq :
      (-1 : ℝ) ^ (K - i₀) * ∏ i : Fin K, (x - z i) =
        ∏ i : Fin K, (if i.val < i₀ then x - z i else z i - x) := by
    have hpow : (-1 : ℝ) ^ (K - i₀) =
        ∏ i : Fin K, (if i.val < i₀ then (1 : ℝ) else -1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, hcard']
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [heq]
  refine Finset.prod_pos fun i _ ↦ ?_
  split_ifs with hi
  · exact sub_pos.mpr (hlt i hi)
  · exact sub_pos.mpr (hgt i (not_lt.mp hi))

private lemma prod_erase_orderEmb_sign {K : ℕ} {z : Fin K → ℝ} (hz : StrictMono z) (j : Fin K) :
    0 < (-1 : ℝ) ^ (K - 1 - j.val) * ∏ i ∈ Finset.univ.erase j, (z j - z i) := by
  have hcard : ((Finset.univ.erase j).filter fun i : Fin K ↦ j < i).card = K - 1 - j.val := by
    refine (Finset.card_nbij (fun i : Fin K ↦ i.val - (j.val + 1)) ?_ ?_ ?_).trans
      (Finset.card_range _)
    · intro i hi
      simp only [Finset.coe_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_ofPred_eq] at hi
      have hlt : j.val < i.val := Fin.lt_def.mp hi.2
      have his := i.isLt
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
    · intro i hi l hl heq
      simp only [Finset.coe_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        Set.mem_ofPred_eq] at hi hl
      have hi1 : j.val < i.val := Fin.lt_def.mp hi.2
      have hl1 : j.val < l.val := Fin.lt_def.mp hl.2
      dsimp only at heq
      exact Fin.ext (by omega)
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      refine ⟨⟨k + j.val + 1, by omega⟩, ?_, by simp⟩
      simp only [Finset.coe_filter, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true,
        Set.mem_ofPred_eq, Fin.ext_iff, Fin.lt_def]
      omega
  have heq :
      (-1 : ℝ) ^ (K - 1 - j.val) * ∏ i ∈ Finset.univ.erase j, (z j - z i) =
        ∏ i ∈ Finset.univ.erase j, (if i < j then z j - z i else z i - z j) := by
    have hpow : (-1 : ℝ) ^ (K - 1 - j.val) =
        ∏ i ∈ Finset.univ.erase j, (if i < j then (1 : ℝ) else -1) := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, ← hcard]
      congr 2
      ext i
      simp only [Finset.mem_filter, Finset.mem_erase, not_lt, and_congr_right_iff]
      rintro ⟨hne, _⟩
      exact ⟨fun h ↦ h.le, fun h ↦ lt_of_le_of_ne h hne.symm⟩
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  rw [heq]
  refine Finset.prod_pos fun i hi ↦ ?_
  have hne : i ≠ j := (Finset.mem_erase.mp hi).1
  split_ifs with hij
  · exact sub_pos.mpr (hz hij)
  · exact sub_pos.mpr (hz (lt_of_le_of_ne (not_lt.mp hij) hne.symm))

/-- Sign law for `exceptionalHermiteEigen lam m` in any open interval between consecutive roots
of `P_{λ, m}^{seed, ℝ}`: when `H_λ^ℝ > 0` and `P` factors into `K` linear root factors times a
strictly positive polynomial `R`, `(-1)^(K - i₀) * φ_{λ, m}(x) > 0` between root `i₀ - 1` and
root `i₀`. -/
theorem negOnePow_mul_eigen_pos_of_between_roots {lam : List ℕ}
    (hH_pos : ∀ x : ℝ, 0 < (exceptionalHermiteDenomPolyR lam).eval x)
    {m K : ℕ} {Z : Finset ℝ} (hZK : Z.card = K) {P R : ℝ[X]}
    (hP_eq : P = exceptionalHermitePolyBySeedR lam m)
    (hPR : P = (∏ r ∈ Z, (X - C r)) * R) (hR : ∀ t : ℝ, 0 < R.eval t)
    {i₀ : ℕ} (hi₀ : i₀ ≤ K) {x : ℝ}
    (hlt : ∀ i : Fin K, i.val < i₀ → Z.orderEmbOfFin hZK i < x)
    (hgt : ∀ i : Fin K, i₀ ≤ i.val → x < Z.orderEmbOfFin hZK i) :
    0 < (-1 : ℝ) ^ (K - i₀) * exceptionalHermiteEigen lam m x := by
  let z := Z.orderEmbOfFin hZK
  have hL_eval : (∏ r ∈ Z, (X - C r)).eval x = ∏ i : Fin K, (x - z i) := by
    rw [eval_prod]
    refine (Finset.prod_bij (fun i _ ↦ z i) (fun i _ ↦ Finset.orderEmbOfFin_mem Z hZK i)
      (fun i₁ _ i₂ _ h ↦ (Z.orderEmbOfFin hZK).injective h)
      (fun r hr ↦ ?_) (fun i _ ↦ by simp)).symm
    have hmem : r ∈ Set.range (Z.orderEmbOfFin hZK) := by
      rwa [Finset.range_orderEmbOfFin Z hZK]
    obtain ⟨i, hi⟩ := hmem
    exact ⟨i, Finset.mem_univ i, hi⟩
  have hP_eval : P.eval x = (∏ i : Fin K, (x - z i)) * R.eval x := by
    rw [hPR, eval_mul, hL_eval]
  have hP_sign : 0 < (-1 : ℝ) ^ (K - i₀) * P.eval x := by
    rw [hP_eval, ← mul_assoc]
    exact mul_pos (prod_sub_orderEmb_sign i₀ hi₀ hlt hgt) (hR x)
  rw [exceptionalHermiteEigen_def, ← hP_eq]
  have hfac : (-1 : ℝ) ^ (K - i₀) *
      (Real.exp (-x ^ 2 / 2) * P.eval x / (exceptionalHermiteDenomPolyR lam).eval x) =
      (Real.exp (-x ^ 2 / 2) / (exceptionalHermiteDenomPolyR lam).eval x) *
        ((-1 : ℝ) ^ (K - i₀) * P.eval x) := by ring
  rw [hfac]
  exact mul_pos (div_pos (Real.exp_pos _) (hH_pos x)) hP_sign

/-- Derivative sign law at the `j`-th ordered real root `r = Z.orderEmbOfFin hZK j` of
`P_{λ, m}^{seed, ℝ}`: `(-1)^(K - 1 - j) * φ'_{λ, m}(r) > 0`. -/
theorem negOnePow_mul_deriv_eigen_pos_at_root {lam : List ℕ}
    (hH_pos : ∀ x : ℝ, 0 < (exceptionalHermiteDenomPolyR lam).eval x)
    {m K : ℕ} {Z : Finset ℝ} (hZK : Z.card = K) {P R : ℝ[X]}
    (hP_eq : P = exceptionalHermitePolyBySeedR lam m)
    (hPR : P = (∏ r ∈ Z, (X - C r)) * R) (hR : ∀ t : ℝ, 0 < R.eval t)
    (j : Fin K) :
    let r := Z.orderEmbOfFin hZK j
    0 < (-1 : ℝ) ^ (K - 1 - j.val) * deriv (exceptionalHermiteEigen lam m) r := by
  dsimp only
  let z := Z.orderEmbOfFin hZK
  let r := z j
  have hL_eq : (∏ s ∈ Z, (X - C s)) =
      (X - C r) * ∏ i ∈ Finset.univ.erase j, (X - C (z i)) := by
    have hZ_eq : (∏ s ∈ Z, (X - C s)) = ∏ i : Fin K, (X - C (z i)) := by
      refine (Finset.prod_bij (fun i _ ↦ z i) (fun i _ ↦ Finset.orderEmbOfFin_mem Z hZK i)
        (fun i₁ _ i₂ _ h ↦ (Z.orderEmbOfFin hZK).injective h)
        (fun s hs ↦ by
          have hmem : s ∈ Set.range (Z.orderEmbOfFin hZK) := by
            rwa [Finset.range_orderEmbOfFin Z hZK]
          obtain ⟨i, hi⟩ := hmem
          exact ⟨i, Finset.mem_univ i, hi⟩) (fun _ _ ↦ rfl)).symm
    rw [hZ_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  let Q := (∏ i ∈ Finset.univ.erase j, (X - C (z i))) * R
  have hPQ : P = (X - C r) * Q := by
    rw [hPR, hL_eq, mul_assoc]
  have hP'_eval : P.derivative.eval r = (∏ i ∈ Finset.univ.erase j, (r - z i)) * R.eval r := by
    have hd : P.derivative = Q + (X - C r) * Q.derivative := by
      rw [hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    rw [hd]
    simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero,
      Q, eval_prod]
  have hP_eval_r : P.eval r = 0 := by simp [hPQ]
  let c : ℝ → ℝ := fun t ↦ Real.exp (-t ^ 2 / 2) / (exceptionalHermiteDenomPolyR lam).eval t
  have hc_diff : DifferentiableAt ℝ c r :=
    (contDiff_exp_neg_half_sq''.differentiable (by simp) r).div
      ((contDiff_poly_eval'' _).differentiable (by simp) r) (hH_pos r).ne'
  have hfn : exceptionalHermiteEigen lam m = fun t ↦ c t * P.eval t :=
    _root_.funext fun t ↦ by simp [exceptionalHermiteEigen_def, hP_eq, c]; ring
  have hderiv_eq : deriv (exceptionalHermiteEigen lam m) r = c r * P.derivative.eval r := by
    rw [hfn, (hc_diff.hasDerivAt.fun_mul (P.hasDerivAt r)).deriv, hP_eval_r, mul_zero, zero_add]
  have hsign : 0 < (-1 : ℝ) ^ (K - 1 - j.val) * P.derivative.eval r := by
    rw [hP'_eval, ← mul_assoc]
    exact mul_pos (prod_erase_orderEmb_sign (Z.orderEmbOfFin hZK).strictMono j) (hR r)
  rw [hderiv_eq, show (-1 : ℝ) ^ (K - 1 - j.val) * (c r * P.derivative.eval r) =
      c r * ((-1 : ℝ) ^ (K - 1 - j.val) * P.derivative.eval r) by ring]
  exact mul_pos (div_pos (Real.exp_pos _) (hH_pos r)) hsign

end SimpleRootsAndSigns

end Polynomial

end
