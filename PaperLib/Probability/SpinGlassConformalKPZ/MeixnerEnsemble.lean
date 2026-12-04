module

public import PaperLib.Probability.SpinGlassConformalKPZ.LaguerreEnsemble
public import PaperLib.Probability.SpinGlassConformalKPZ.RobinsonSchensted

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde

/-!
# The Meixner Ensemble Combinatorial Identity via RSK, LGV, and Vandermonde

Pure-proof under standard Lean axioms of the deterministic Meixner combinatorial identity
(`hasMeixnerIdentity`) for
`1 ≤ N ≤ M`, connecting directed last-passage percolation on `M × N` geometric matrices to the
Meixner orthogonal polynomial ensemble sum `meixnerSum M N q L`:

1. **SSYT ↔ Gelfand–Tsetlin ↔ Non-Intersecting Lattice Paths**: bijection between semistandard
   Young tableaux of shape `sh` and non-intersecting monotone lattice path tuples, with single-path
   counts given by binomial coefficients.
2. **Lindström–Gessel–Viennot (LGV) Determinant (`card_ssyt_eq_det_choose`)**: exact determinant
   formula for the number of SSYTs of shape `sh`, proved via a prefix-swap sign-reversing
   involution on intersecting path configurations.
3. **Pascal Column Reduction and Vandermonde Formula (`card_ssyt_eq_vandermonde`)**: reduction of
   the LGV binomial determinant to a Vandermonde determinant times row and column factorial factors.
4. **Meixner Combinatorial Identity (`hasMeixnerIdentity`)**: assembly via the RSK bijection,
   Schensted's first-row theorem, finite-support reduction of the `tsum`, and permutation
   symmetrization.
-/

@[expose] public section

open Finset Function
open scoped Matrix Polynomial

namespace ProbabilityTheory

/-! ### 1. Monotone Lattice Paths and SSYT–Path Bijection -/

section LatticePaths

/-- A monotone lattice path of width `K` from height `a` to height `b`. -/
private abbrev LatticePath (K a b : ℕ) :=
  { y : Fin (K + 1) → ℕ // Monotone y ∧ y 0 = a ∧ y (Fin.last K) = b }

private instance fintypeLatticePath (K a b : ℕ) : Fintype (LatticePath K a b) :=
  Fintype.ofEquiv
    { y : Fin (K + 1) → Fin (b + 1) // Monotone y ∧ (y 0).1 = a ∧ (y (Fin.last K)).1 = b }
    { toFun := fun y ↦
        ⟨fun t ↦ (y.1 t).1, fun _ _ h ↦ y.2.1 h, y.2.2.1, y.2.2.2⟩
      invFun := fun y ↦
        ⟨fun t ↦ ⟨y.1 t, Nat.lt_succ_of_le (le_of_le_of_eq (y.2.1 (Fin.le_last t)) y.2.2.2)⟩,
          fun _ _ h ↦ Fin.le_def.mpr (y.2.1 h), y.2.2.1, y.2.2.2⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ Fin.ext rfl)
      right_inv := fun _ ↦ Subtype.ext (funext fun _ ↦ rfl) }

private lemma latticePath_heq {K a b₁ b₂ : ℕ} (hb : b₁ = b₂)
    {y₁ : LatticePath K a b₁} {y₂ : LatticePath K a b₂} (h : y₁.1 = y₂.1) : HEq y₁ y₂ := by
  subst hb; exact heq_of_eq (Subtype.ext h)

/-- Hockey-stick binomial identity: `∑ d < n + 1, C(d + m, m) = C(n + m + 1, m + 1)`. -/
private lemma sum_range_add_choose (m n : ℕ) :
    ∑ d ∈ Finset.range (n + 1), Nat.choose (d + m) m = Nat.choose (n + m + 1) (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show n + 1 + m + 1 = (n + m + 1) + 1 by omega,
      Nat.choose_succ_succ (n + m + 1) m, show n + 1 + m = n + m + 1 by omega, add_comm]

private lemma card_latticePath (K : ℕ) (hK : 1 ≤ K) : ∀ (a b : ℕ),
    Fintype.card (LatticePath K a b) =
      if a ≤ b then Nat.choose (b - a + K - 1) (K - 1) else 0 := by
  induction K with
  | zero => omega
  | succ K ih =>
    intro a b
    by_cases hab : a ≤ b
    · simp only [hab, ↓reduceIte]
      cases K with
      | zero =>
        have huniq : Unique (LatticePath 1 a b) :=
          { default := ⟨fun t ↦ if t.1 = 0 then a else b,
              fun i j hij ↦ by
                have hij' : i.1 ≤ j.1 := hij
                dsimp only; split_ifs <;> omega,
              by simp, by simp⟩
            uniq := fun y ↦ Subtype.ext <| funext fun t ↦ by
              rcases Nat.eq_zero_or_pos t.1 with h0 | hpos
              · have ht : t = 0 := Fin.ext h0; rw [ht, y.2.2.1]; simp
              · have ht : t = Fin.last 1 := Fin.ext (by simp; have := t.2; omega)
                rw [ht, y.2.2.2]; simp }
        simp [Fintype.card_unique]
      | succ K' =>
        let e : LatticePath (K' + 2) a b ≃
            Σ d : Fin (b - a + 1), LatticePath (K' + 1) a (a + d.1) :=
          { toFun := fun y ↦
              have hy0 : a ≤ y.1 (Fin.castSucc (Fin.last (K' + 1))) :=
                le_of_eq_of_le y.2.2.1.symm (y.2.1 (Fin.zero_le _))
              have hyb : y.1 (Fin.castSucc (Fin.last (K' + 1))) ≤ b :=
                le_of_le_of_eq (y.2.1 (Fin.le_last _)) y.2.2.2
              ⟨⟨y.1 (Fin.castSucc (Fin.last (K' + 1))) - a, by omega⟩,
                ⟨fun t ↦ y.1 t.castSucc,
                  fun _ _ h ↦ y.2.1 (Fin.castSucc_le_castSucc_iff.mpr h),
                  by simpa using y.2.2.1, by dsimp; omega⟩⟩
            invFun := fun ⟨d, y⟩ ↦
              ⟨Fin.snoc (α := fun _ ↦ ℕ) y.1 b,
                fun i j hij ↦ by
                  revert hij
                  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
                    refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
                  · simp
                  · exact absurd hij (not_le_of_gt (Fin.castSucc_lt_last j'))
                  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
                    exact le_trans (y.2.1 (Fin.le_last i')) (by rw [y.2.2.2]; omega)
                  · simp only [Fin.snoc_castSucc]
                    exact y.2.1 (Fin.castSucc_le_castSucc_iff.mp hij),
                by simpa using y.2.2.1, by simp⟩
            left_inv := fun y ↦ Subtype.ext <| funext fun t ↦
              Fin.lastCases (by simpa using y.2.2.2.symm) (fun t' ↦ by simp) t
            right_inv := fun ⟨d, y⟩ ↦ by
              have hval : Fin.snoc (α := fun _ ↦ ℕ) y.1 b (Fin.castSucc (Fin.last (K' + 1))) =
                  a + d.1 := by simp [Fin.snoc_castSucc, y.2.2.2]
              have hd : (⟨Fin.snoc (α := fun _ ↦ ℕ) y.1 b
                  (Fin.castSucc (Fin.last (K' + 1))) - a, by
                  have := d.2; rw [hval]; omega⟩ : Fin (b - a + 1)) = d :=
                Fin.ext (by dsimp only; rw [hval]; omega)
              refine Sigma.ext hd ?_
              exact latticePath_heq (congrArg (fun x : Fin (b - a + 1) ↦ a + x.1) hd)
                (funext fun t ↦ by simp) }
        rw [Fintype.card_congr e, Fintype.card_sigma, Fin.sum_univ_eq_sum_range
          (fun d ↦ Fintype.card (LatticePath (K' + 1) a (a + d)))]
        have hstep : ∀ d ∈ Finset.range (b - a + 1),
            Fintype.card (LatticePath (K' + 1) a (a + d)) = Nat.choose (d + K') K' := fun d _ ↦ by
          rw [ih (by omega) a (a + d)]
          simp only [Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
          simp [show d + (K' + 1) - 1 = d + K' by omega]
        rw [Finset.sum_congr rfl hstep, sum_range_add_choose]
        congr 1
    · simp only [hab, ↓reduceIte]
      have hemp : IsEmpty (LatticePath (K + 1) a b) :=
        ⟨fun y ↦ hab (le_of_eq_of_le y.2.2.1.symm
          (le_of_le_of_eq (y.2.1 (Fin.zero_le _)) y.2.2.2))⟩
      exact Fintype.card_eq_zero

private lemma card_latticePath_shift {K N : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K)
    (h : ℕ) (j : Fin N) :
    Fintype.card (LatticePath K (N - 1 - j.1) h) = Nat.choose (h + (K - N) + j.1) (K - 1) := by
  rw [card_latticePath K (by omega)]
  by_cases hle : N - 1 - j.1 ≤ h
  · simp only [hle, ↓reduceIte]; congr 1; omega
  · simp only [hle, ↓reduceIte]
    exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Non-intersecting shifted monotone lattice path tuples corresponding to SSYTs of shape `sh`. -/
private abbrev NonInterPathTuple (K N : ℕ) (sh : Fin N → ℕ) :=
  { y : Fin N → Fin (K + 1) → ℕ //
    (∀ i, Monotone (y i)) ∧ (∀ i, y i 0 = N - 1 - i.1) ∧
    (∀ i, y i (Fin.last K) = sh i + (N - 1 - i.1)) ∧
    (∀ (k : Fin K) (i j : Fin N), i < j → y j k.succ < y i k.castSucc) }

/-- Build a weakly increasing list from a monotone cumulative-count function `f` (`f 0 = 0`). -/
private def rowOfSubShape {K : ℕ} (f : Fin (K + 1) → ℕ) : List (Fin K) :=
  (List.finRange K).flatMap fun k : Fin K ↦ List.replicate (f k.succ - f k.castSucc) k

private lemma rowOfSubShape_pairwise {K : ℕ} (f : Fin (K + 1) → ℕ) :
    (rowOfSubShape f).Pairwise (· ≤ ·) := by
  refine List.pairwise_flatMap.mpr ⟨fun k _ ↦ List.pairwise_replicate.mpr (Or.inr le_rfl), ?_⟩
  refine (List.pairwise_lt_finRange K).imp_of_mem fun {k₁ k₂} _ _ hlt x hx y hy ↦ ?_
  rw [(List.mem_replicate.mp hx).2, (List.mem_replicate.mp hy).2]
  exact le_of_lt hlt

private lemma rowOfSubShape_filter_length {K : ℕ} {f : Fin (K + 1) → ℕ}
    (hf : Monotone f) (hf0 : f 0 = 0) (t : Fin (K + 1)) :
    ((rowOfSubShape f).filter (fun x : Fin K ↦ decide (x.1 < t.1))).length = f t := by
  rw [rowOfSubShape, List.filter_flatMap, List.length_flatMap, ← Fin.sum_univ_def]
  have hterm : ∀ k : Fin K,
      ((List.replicate (f k.succ - f k.castSucc) k).filter
        (fun x : Fin K ↦ decide (x.1 < t.1))).length =
      if k.1 < t.1 then f k.succ - f k.castSucc else 0 := fun k ↦ by
    by_cases hkt : k.1 < t.1
    · simp only [hkt, ↓reduceIte]
      rw [List.filter_eq_self.mpr (fun x hx ↦ by
        rw [(List.mem_replicate.mp hx).2]; exact decide_eq_true hkt), List.length_replicate]
    · simp only [hkt, ↓reduceIte]
      rw [List.filter_eq_nil_iff.mpr (fun x hx ↦ by
        rw [(List.mem_replicate.mp hx).2]; simp [hkt]), List.length_nil]
  simp_rw [hterm]; clear hterm
  rcases t with ⟨m, hm⟩
  induction m with
  | zero => simpa using hf0.symm
  | succ m ih =>
    have hmK : m < K := by omega
    have hsplit : ∀ k : Fin K,
        (if k.1 < m + 1 then f k.succ - f k.castSucc else 0) =
        (if k.1 < m then f k.succ - f k.castSucc else 0) +
        (if k = ⟨m, hmK⟩ then f ⟨m + 1, hm⟩ - f ⟨m, by omega⟩ else 0) := fun k ↦ by
      by_cases h1 : k.1 < m
      · have hne : k ≠ ⟨m, hmK⟩ := fun h ↦ by rw [h] at h1; dsimp at h1; omega
        simp [h1, Nat.lt_succ_of_lt h1, hne]
      · by_cases h2 : k = ⟨m, hmK⟩
        · rw [h2]; simp [Fin.succ, Fin.castSucc]
        · have hge : ¬ k.1 < m + 1 := by
            have : k.1 ≠ m := fun h ↦ h2 (Fin.ext h); omega
          simp [h1, h2, hge]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rw [ih (by omega)]
    have hle : f ⟨m, by omega⟩ ≤ f ⟨m + 1, hm⟩ := hf (Fin.mk_le_mk.mpr (by omega))
    omega

private lemma filter_lt_iff_of_pairwise_row {K : ℕ} {l : List (Fin K)} (hl : l.Pairwise (· ≤ ·))
    (k : ℕ) : ∀ (c : ℕ) (hc : c < l.length),
      (l[c]'hc).1 < k ↔ c < (l.filter (fun x : Fin K ↦ decide (x.1 < k))).length := by
  induction l with
  | nil => intro c hc; simp at hc
  | cons a xs ih =>
    have ⟨ha, hxs⟩ := List.pairwise_cons.mp hl
    intro c hc
    by_cases hak : a.1 < k
    · simp only [List.filter_cons, decide_eq_true hak, ↓reduceIte, List.length_cons]
      cases c with
      | zero => simp [hak]
      | succ c' => simpa using ih hxs c' (Nat.lt_of_succ_lt_succ hc)
    · have hnil : ((a :: xs).filter (fun x : Fin K ↦ decide (x.1 < k))) = [] :=
        List.filter_eq_nil_iff.mpr fun x hx ↦ by
          have hax : a ≤ x := (List.mem_cons.mp hx).elim (· ▸ le_rfl) (ha x)
          have hax' : a.1 ≤ x.1 := hax
          simp [show ¬ x.1 < k by omega]
      rw [hnil, List.length_nil]
      refine ⟨fun hlt ↦ absurd hlt ?_, fun h ↦ absurd h (Nat.not_lt_zero _)⟩
      have hax : a ≤ (a :: xs)[c]'hc := by
        cases c with | zero => exact le_rfl | succ c' => exact ha _ (List.getElem_mem _)
      have hax' : a.1 ≤ ((a :: xs)[c]'hc).1 := hax
      omega

/-- Bijection between SSYTs of shape `sh` and non-intersecting shifted lattice path tuples. -/
private def ssytEquivNonInterPaths {K N : ℕ} (sh : Fin N → ℕ) :
    { T : SSYT K N // T.shape = sh } ≃ NonInterPathTuple K N sh where
  toFun T :=
    ⟨fun i k ↦ T.1.subShape k.1 i + (N - 1 - i.1),
      fun i k₁ k₂ hk ↦ Nat.add_le_add_right (T.1.subShape_mono hk i) _,
      fun i ↦ by simp,
      fun i ↦ by dsimp only; rw [Fin.val_last, T.1.subShape_self i, congrFun T.2 i],
      fun k i j hij ↦ by
        have hint := T.1.subShape_interlace k.1 hij
        have hij' : i.1 < j.1 := hij
        have hj := j.2
        simp only [Fin.val_succ, Fin.val_castSucc]; omega⟩
  invFun y :=
    let g : Fin N → Fin (K + 1) → ℕ := fun i k ↦ y.1 i k - (N - 1 - i.1)
    have hge : ∀ i k, N - 1 - i.1 ≤ y.1 i k := fun i k ↦ y.2.2.1 i ▸ y.2.1 i (Fin.zero_le k)
    have hg_mono : ∀ i, Monotone (g i) := fun i k₁ k₂ hk ↦ Nat.sub_le_sub_right (y.2.1 i hk) _
    have hg0 : ∀ i, g i 0 = 0 := fun i ↦ by dsimp only [g]; rw [y.2.2.1 i, Nat.sub_self]
    have hsub : ∀ i (t : Fin (K + 1)),
        ((rowOfSubShape (g i)).filter (fun x : Fin K ↦ decide (x.1 < t.1))).length = g i t :=
      fun i t ↦ rowOfSubShape_filter_length (hg_mono i) (hg0 i) t
    have hlen : ∀ i, (rowOfSubShape (g i)).length = sh i := fun i ↦ by
      have h1 := hsub i (Fin.last K)
      simp only [Fin.val_last] at h1
      rw [List.filter_eq_self.mpr (fun (x : Fin K) _ ↦ decide_eq_true x.2)] at h1
      rw [h1]; dsimp only [g]; rw [y.2.2.2.1 i]; omega
    let T : SSYT K N :=
      { rows := fun i ↦ rowOfSubShape (g i)
        row_sorted := fun i ↦ rowOfSubShape_pairwise (g i)
        col_strict := rowColStrict_of_adj fun m hm c hcm ↦ by
          let im : Fin N := ⟨m, by omega⟩
          let im1 : Fin N := ⟨m + 1, hm⟩
          let k : Fin K := (rowOfSubShape (g im1))[c]'hcm
          have hck : c < g im1 k.succ := by
            rw [← hsub im1 k.succ]
            exact (filter_lt_iff_of_pairwise_row (rowOfSubShape_pairwise _) (k.1 + 1) c hcm).mp
              (Nat.lt_succ_self k.1)
          have hni := y.2.2.2.2 k im im1 (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
          have hge1 := hge im1 k.succ; have hge0 := hge im k.castSucc
          have hint : g im1 k.succ ≤ g im k.castSucc := by dsimp only [g, im, im1] at *; omega
          have hc_lt : c < g im k.castSucc := lt_of_lt_of_le hck hint
          have hc_len : c < (rowOfSubShape (g im)).length := by
            have h1 := hsub im (Fin.last K)
            simp only [Fin.val_last] at h1
            rw [List.filter_eq_self.mpr (fun (x : Fin K) _ ↦ decide_eq_true x.2)] at h1
            exact lt_of_lt_of_le hc_lt (h1 ▸ hg_mono im (Fin.le_last _))
          refine ⟨hc_len, ?_⟩
          have hlt := (filter_lt_iff_of_pairwise_row (rowOfSubShape_pairwise _) k.1 c hc_len).mpr
            (by
              have h2 := hsub im k.castSucc
              simp only [Fin.val_castSucc] at h2; rw [h2]; exact hc_lt)
          exact Fin.lt_def.mpr hlt }
    ⟨T, funext fun i ↦ by rw [SSYT.shape_def]; exact hlen i⟩
  left_inv T := Subtype.ext <| SSYT.ext_of_subShape fun k ↦ funext fun i ↦ by
    let f : Fin (K + 1) → ℕ := fun t ↦ T.1.subShape t.1 i + (N - 1 - i.1) - (N - 1 - i.1)
    have hf_mono : Monotone f := fun a b hab ↦
      Nat.sub_le_sub_right (Nat.add_le_add_right (T.1.subShape_mono hab i) _) _
    have hf0 : f 0 = 0 := by simp [f]
    by_cases hk : k ≤ K
    · have h1 := rowOfSubShape_filter_length hf_mono hf0 ⟨k, Nat.lt_succ_of_le hk⟩
      simpa [SSYT.subShape_def, f] using h1
    · have hgeK : ∀ (U : SSYT K N), U.subShape k i = U.shape i := fun U ↦ by
        rw [SSYT.subShape_def, SSYT.shape_def,
          List.filter_eq_self.mpr fun (x : Fin K) _ ↦ decide_eq_true (Nat.lt_trans x.2 (by omega))]
      rw [hgeK, hgeK]
      have h1 := rowOfSubShape_filter_length hf_mono hf0 (Fin.last K)
      simp only [Fin.val_last,
        List.filter_eq_self.mpr fun (x : Fin K) _ ↦ decide_eq_true x.2] at h1
      simpa [SSYT.shape_def, f] using h1
  right_inv y := Subtype.ext <| funext fun i ↦ funext fun k ↦ by
    have hge : N - 1 - i.1 ≤ y.1 i k := y.2.2.1 i ▸ y.2.1 i (Fin.zero_le k)
    have h1 := rowOfSubShape_filter_length
      (fun a b hab ↦ Nat.sub_le_sub_right (y.2.1 i hab) _)
      (by rw [y.2.2.1 i, Nat.sub_self]) k
    change ((rowOfSubShape (fun t ↦ y.1 i t - (N - 1 - i.1))).filter
      (fun x : Fin K ↦ decide (x.1 < k.1))).length + (N - 1 - i.1) = y.1 i k
    rw [h1]; omega

end LatticePaths

/-! ### 2. Lindström–Gessel–Viennot (LGV) Determinant for SSYTs -/

section LGVDeterminant

/-- Path `y` visits vertical segment `(k, r)` if `y k ≤ r ≤ y (k + 1)`. -/
private def Visits {K : ℕ} (y : Fin (K + 1) → ℕ) (k : Fin K) (r : ℕ) : Prop :=
  y k.castSucc ≤ r ∧ r ≤ y k.succ

private instance decidableVisits {K : ℕ} (y : Fin (K + 1) → ℕ) (k : Fin K) (r : ℕ) :
    Decidable (Visits y k r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A path configuration `(σ, y)` matching start heights `N - 1 - (σ i)` to end heights
`sh i + (N - 1 - i)`. -/
private abbrev PathConfig (K N : ℕ) (sh : Fin N → ℕ) :=
  Σ σ : Equiv.Perm (Fin N), ∀ i : Fin N, LatticePath K (N - 1 - (σ i).1) (sh i + (N - 1 - i.1))

private def PathConfig.val {K N : ℕ} {sh : Fin N → ℕ}
    (cfg : PathConfig K N sh) (i : Fin N) (t : Fin (K + 1)) : ℕ :=
  (cfg.2 i).1 t

/-- A path configuration is non-intersecting if no two distinct paths share a point `(k, r)`. -/
private def IsNonInter {K N : ℕ} {sh : Fin N → ℕ} (cfg : PathConfig K N sh) : Prop :=
  ∀ (k : Fin K) (r : ℕ) (i j : Fin N), i ≠ j →
    ¬ (Visits (cfg.val i) k r ∧ Visits (cfg.val j) k r)

private lemma perm_eq_one_of_strictMono {N : ℕ} {σ : Equiv.Perm (Fin N)} (hσ : StrictMono σ) :
    σ = 1 := by
  have hge : ∀ i : Fin N, i.1 ≤ (σ i).1 := fun ⟨m, hm⟩ ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt : (σ ⟨m, by omega⟩).1 < (σ ⟨m + 1, hm⟩).1 :=
        hσ (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
      have hih := ih (by omega); dsimp only at hih ⊢; omega
  have hsum : ∑ i : Fin N, (σ i).1 = ∑ i : Fin N, i.1 :=
    Equiv.sum_comp σ (fun i : Fin N ↦ i.1)
  ext i
  have heq : (σ i).1 = i.1 := by
    by_contra hne
    have hlt : i.1 < (σ i).1 := lt_of_le_of_ne (hge i) (Ne.symm hne)
    have hstrict : ∑ j : Fin N, j.1 < ∑ j : Fin N, (σ j).1 :=
      Finset.sum_lt_sum (fun j _ ↦ hge j) ⟨i, Finset.mem_univ i, hlt⟩
    omega
  exact heq

private lemma nonInter_strict_order {K N : ℕ} {sh : Fin N → ℕ} {cfg : PathConfig K N sh}
    (hni : IsNonInter cfg) {i j : Fin N} (h0 : cfg.val i 0 < cfg.val j 0) :
    ∀ t : Fin (K + 1), cfg.val i t < cfg.val j t := by
  have hij : i ≠ j := fun h ↦ by subst h; exact lt_irrefl _ h0
  rintro ⟨m, hm⟩
  induction m with
  | zero => exact h0
  | succ m ih =>
    let k : Fin K := ⟨m, by omega⟩
    have hprev : cfg.val i k.castSucc < cfg.val j k.castSucc := ih (by omega)
    have hmi : cfg.val i k.castSucc ≤ cfg.val i k.succ := (cfg.2 i).2.1 (Fin.castSucc_le_succ k)
    have hmj : cfg.val j k.castSucc ≤ cfg.val j k.succ := (cfg.2 j).2.1 (Fin.castSucc_le_succ k)
    have hlt : cfg.val i k.succ < cfg.val j k.castSucc := by
      by_contra hnot
      exact hni k (cfg.val j k.castSucc) i j hij ⟨⟨by omega, by omega⟩, ⟨le_rfl, hmj⟩⟩
    exact lt_of_lt_of_le hlt hmj

private lemma nonInter_perm_eq_one {K N : ℕ} {sh : Fin N → ℕ} (hsh : Antitone sh)
    {cfg : PathConfig K N sh} (hni : IsNonInter cfg) : cfg.1 = 1 := by
  apply perm_eq_one_of_strictMono
  intro i j hij
  by_contra hnot
  have hlt_val : (cfg.1 j).1 < (cfg.1 i).1 :=
    lt_of_le_of_ne (le_of_not_gt hnot) (fun h ↦ ne_of_lt hij (cfg.1.injective (Fin.ext h.symm)))
  have h0 : cfg.val i 0 < cfg.val j 0 := by
    change (cfg.2 i).1 0 < (cfg.2 j).1 0
    rw [(cfg.2 i).2.2.1, (cfg.2 j).2.2.1]
    have := (cfg.1 i).2; omega
  have hK := nonInter_strict_order hni h0 (Fin.last K)
  change (cfg.2 i).1 (Fin.last K) < (cfg.2 j).1 (Fin.last K) at hK
  rw [(cfg.2 i).2.2.2, (cfg.2 j).2.2.2] at hK
  have hsh_le : sh j ≤ sh i := hsh (le_of_lt hij)
  have hij' : i.1 < j.1 := hij; have := j.2; omega

private lemma isNonInter_iff_strict {K N : ℕ} {sh : Fin N → ℕ} (hsh : Antitone sh)
    (cfg : PathConfig K N sh) :
    IsNonInter cfg ↔
      cfg.1 = 1 ∧ ∀ (k : Fin K) (i j : Fin N), i < j → cfg.val j k.succ < cfg.val i k.castSucc := by
  constructor
  · intro hni
    have h1 := nonInter_perm_eq_one hsh hni
    refine ⟨h1, fun k i j hij ↦ ?_⟩
    have h0 : cfg.val j 0 < cfg.val i 0 := by
      change (cfg.2 j).1 0 < (cfg.2 i).1 0
      rw [(cfg.2 j).2.2.1, (cfg.2 i).2.2.1, h1]
      have hij' : i.1 < j.1 := hij; have := j.2; simp; omega
    have hprev := nonInter_strict_order hni h0 k.castSucc
    have hmi := (cfg.2 i).2.1 (Fin.castSucc_le_succ k)
    have hmj := (cfg.2 j).2.1 (Fin.castSucc_le_succ k)
    by_contra hnot
    exact hni k (cfg.val i k.castSucc) i j (ne_of_lt hij) ⟨⟨le_rfl, hmi⟩, ⟨by omega, by omega⟩⟩
  · rintro ⟨_, hlt⟩ k r i j hij ⟨hi, hj⟩
    rcases lt_or_gt_of_ne hij with h | h
    · have := hlt k i j h; unfold Visits at hi hj; omega
    · have := hlt k j i h; unfold Visits at hi hj; omega

private lemma pathConfig_ext {K N : ℕ} {sh : Fin N → ℕ} {c₁ c₂ : PathConfig K N sh}
    (hσ : c₁.1 = c₂.1) (hy : ∀ i t, c₁.val i t = c₂.val i t) : c₁ = c₂ := by
  rcases c₁ with ⟨σ₁, y₁⟩; rcases c₂ with ⟨σ₂, y₂⟩; dsimp only at hσ; subst hσ
  congr 1; funext i; exact Subtype.ext (funext (hy i))

/-- Non-intersecting path configurations biject with non-intersecting path tuples (and SSYTs). -/
private def nonInterEquivTuple {K N : ℕ} {sh : Fin N → ℕ} (hsh : Antitone sh) :
    { cfg : PathConfig K N sh // IsNonInter cfg } ≃ NonInterPathTuple K N sh where
  toFun c :=
    have h := (isNonInter_iff_strict hsh c.1).mp c.2
    ⟨fun i t ↦ c.1.val i t, fun i ↦ (c.1.2 i).2.1,
      fun i ↦ by change (c.1.2 i).1 0 = _; rw [(c.1.2 i).2.2.1, h.1]; rfl,
      fun i ↦ (c.1.2 i).2.2.2, h.2⟩
  invFun y :=
    ⟨⟨1, fun i ↦ ⟨y.1 i, y.2.1 i, y.2.2.1 i, y.2.2.2.1 i⟩⟩,
      (isNonInter_iff_strict hsh _).mpr ⟨rfl, y.2.2.2.2⟩⟩
  left_inv c := by
    have h1 := nonInter_perm_eq_one hsh c.2
    apply Subtype.ext; rcases c with ⟨⟨σ, ys⟩, hc⟩; dsimp only at h1; subst h1; rfl
  right_inv _ := Subtype.ext rfl

/-- Boundedness of any intersection height `r` by `B = sh 0 + N`. -/
private lemma visits_le_bound {K N : ℕ} (hN : 1 ≤ N) {sh : Fin N → ℕ} (hsh : Antitone sh)
    (cfg : PathConfig K N sh) {k : Fin K} {r : ℕ} {i : Fin N} (hv : Visits (cfg.val i) k r) :
    r ≤ sh ⟨0, hN⟩ + N := by
  have h1 : cfg.val i k.succ ≤ cfg.val i (Fin.last K) := (cfg.2 i).2.1 (Fin.le_last _)
  have h2 : cfg.val i (Fin.last K) = sh i + (N - 1 - i.1) := (cfg.2 i).2.2.2
  have h3 : sh i ≤ sh ⟨0, hN⟩ := hsh (Fin.mk_le_mk.mpr (Nat.zero_le i.1))
  have h4 := hv.2; omega

/-- Canonical lexicographically first intersection `(k₀, r₀, i₀, j₀)` of an intersecting
path configuration. -/
private lemma exists_canon_inter {K N : ℕ} (hN : 1 ≤ N) {sh : Fin N → ℕ} (hsh : Antitone sh)
    {cfg : PathConfig K N sh} (hint : ¬ IsNonInter cfg) :
    ∃ (k₀ : Fin K) (r₀ : Fin (sh ⟨0, hN⟩ + N + 1)) (i₀ j₀ : Fin N),
      i₀ < j₀ ∧ Visits (cfg.val i₀) k₀ r₀.1 ∧ Visits (cfg.val j₀) k₀ r₀.1 ∧
      (∀ k : Fin K, k < k₀ → ∀ (r : ℕ) (i j : Fin N), i ≠ j →
        ¬ (Visits (cfg.val i) k r ∧ Visits (cfg.val j) k r)) ∧
      (∀ r : ℕ, r < r₀.1 → ∀ (i j : Fin N), i ≠ j →
        ¬ (Visits (cfg.val i) k₀ r ∧ Visits (cfg.val j) k₀ r)) ∧
      (∀ i : Fin N, Visits (cfg.val i) k₀ r₀.1 → i₀ ≤ i) ∧
      (∀ j : Fin N, i₀ < j → Visits (cfg.val j) k₀ r₀.1 → j₀ ≤ j) := by
  let B := sh ⟨0, hN⟩ + N
  have hex : ∃ k : Fin K, ∃ r : Fin (B + 1), ∃ i j : Fin N,
      i < j ∧ Visits (cfg.val i) k r.1 ∧ Visits (cfg.val j) k r.1 := by
    by_contra hno
    apply hint; intro k r i j hij ⟨hi, hj⟩
    have hr : r < B + 1 := Nat.lt_succ_of_le (visits_le_bound hN hsh cfg hi)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hno ⟨k, ⟨r, hr⟩, i, j, h, hi, hj⟩
    · exact hno ⟨k, ⟨r, hr⟩, j, i, h, hj, hi⟩
  let Sk := Finset.univ.filter fun k : Fin K ↦
    ∃ r : Fin (B + 1), ∃ i j : Fin N, i < j ∧ Visits (cfg.val i) k r.1 ∧ Visits (cfg.val j) k r.1
  have hSk : Sk.Nonempty := let ⟨k, hk⟩ := hex; ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let k₀ := Sk.min' hSk
  have hk₀_mem := (Finset.mem_filter.mp (Finset.min'_mem Sk hSk)).2
  let Sr := Finset.univ.filter fun r : Fin (B + 1) ↦
    ∃ i j : Fin N, i < j ∧ Visits (cfg.val i) k₀ r.1 ∧ Visits (cfg.val j) k₀ r.1
  have hSr : Sr.Nonempty :=
    let ⟨r, hr⟩ := hk₀_mem; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let r₀ := Sr.min' hSr
  have hr₀_mem := (Finset.mem_filter.mp (Finset.min'_mem Sr hSr)).2
  let Si := Finset.univ.filter fun i : Fin N ↦ Visits (cfg.val i) k₀ r₀.1
  have hSi : Si.Nonempty :=
    let ⟨i, _, _, hi, _⟩ := hr₀_mem; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let i₀ := Si.min' hSi
  have hi₀_v := (Finset.mem_filter.mp (Finset.min'_mem Si hSi)).2
  let Sj := Finset.univ.filter fun j : Fin N ↦ i₀ < j ∧ Visits (cfg.val j) k₀ r₀.1
  have hSj : Sj.Nonempty := by
    obtain ⟨a, b, hab, ha, hb⟩ := hr₀_mem
    have hle : i₀ ≤ a := Finset.min'_le Si a (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, lt_of_le_of_lt hle hab, hb⟩⟩
  let j₀ := Sj.min' hSj
  have hj₀_mem := (Finset.mem_filter.mp (Finset.min'_mem Sj hSj)).2
  refine ⟨k₀, r₀, i₀, j₀, hj₀_mem.1, hi₀_v, hj₀_mem.2, ?_, ?_, ?_, ?_⟩
  · intro k hk r i j hij ⟨hi, hj⟩
    have hr : r < B + 1 := Nat.lt_succ_of_le (visits_le_bound hN hsh cfg hi)
    have hmem : k ∈ Sk := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨r, hr⟩,
      (lt_or_gt_of_ne hij).elim (fun h ↦ ⟨i, j, h, hi, hj⟩) (fun h ↦ ⟨j, i, h, hj, hi⟩)⟩
    exact not_le_of_gt hk (Finset.min'_le Sk k hmem)
  · intro r hr i j hij ⟨hi, hj⟩
    have hrb : r < B + 1 := Nat.lt_trans hr r₀.2
    have hmem : (⟨r, hrb⟩ : Fin (B + 1)) ∈ Sr := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (lt_or_gt_of_ne hij).elim (fun h ↦ ⟨i, j, h, hi, hj⟩) (fun h ↦ ⟨j, i, h, hj, hi⟩)⟩
    exact not_le_of_gt (Fin.mk_lt_mk.mpr hr) (Finset.min'_le Sr ⟨r, hrb⟩ hmem)
  · intro i hi; exact Finset.min'_le Si i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  · intro j hj hjj; exact Finset.min'_le Sj j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj, hjj⟩)

/-- Swap the prefixes `t ≤ k₀` of paths `i₀` and `j₀` at a shared point `(k₀, r₀)`. -/
private def swapPrefix {K N : ℕ} {sh : Fin N → ℕ} (cfg : PathConfig K N sh)
    (k₀ : Fin K) (r₀ : ℕ) (i₀ j₀ : Fin N)
    (hi₀ : Visits (cfg.val i₀) k₀ r₀) (hj₀ : Visits (cfg.val j₀) k₀ r₀) :
    PathConfig K N sh :=
  let τ := Equiv.swap i₀ j₀
  ⟨cfg.1 * τ, fun m ↦
    ⟨fun t ↦ if t.1 ≤ k₀.1 then cfg.val (τ m) t else cfg.val m t,
      fun t₁ t₂ ht ↦ by
        have ht' : t₁.1 ≤ t₂.1 := ht
        by_cases h₂ : t₂.1 ≤ k₀.1
        · simp only [show t₁.1 ≤ k₀.1 by omega, h₂, ↓reduceIte]
          exact (cfg.2 (τ m)).2.1 ht
        · by_cases h₁ : t₁.1 ≤ k₀.1
          · simp only [h₁, h₂, ↓reduceIte]
            by_cases hm1 : m = i₀
            · rw [hm1, show τ i₀ = j₀ from Equiv.swap_apply_left i₀ j₀]
              exact le_trans ((cfg.2 j₀).2.1 (Fin.le_def.mpr h₁))
                (le_trans hj₀.1 (le_trans hi₀.2 ((cfg.2 i₀).2.1 (Fin.le_def.mpr (by simp; omega)))))
            · by_cases hm2 : m = j₀
              · rw [hm2, show τ j₀ = i₀ from Equiv.swap_apply_right i₀ j₀]
                exact le_trans ((cfg.2 i₀).2.1 (Fin.le_def.mpr h₁))
                  (le_trans hi₀.1
                    (le_trans hj₀.2 ((cfg.2 j₀).2.1 (Fin.le_def.mpr (by simp; omega)))))
              · rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2]; exact (cfg.2 m).2.1 ht
          · simp only [h₁, h₂, ↓reduceIte]; exact (cfg.2 m).2.1 ht,
      by simp only [Fin.val_zero, Nat.zero_le, ↓reduceIte, PathConfig.val,
        (cfg.2 (τ m)).2.2.1]; rfl,
      by simp only [Fin.val_last, show ¬ K ≤ k₀.1 by omega, ↓reduceIte, PathConfig.val,
        (cfg.2 m).2.2.2]⟩⟩

/-- Key invariance lemma for `swapPrefix`: visits are preserved up to `τ = swap i₀ j₀` for all
`k < k₀` and all `(k₀, r)` with `r < r₀`, and preserved pointwise at `(k₀, r₀)`. -/
private lemma swapPrefix_visits {K N : ℕ} {sh : Fin N → ℕ} (cfg : PathConfig K N sh)
    (k₀ : Fin K) (r₀ : ℕ) (i₀ j₀ : Fin N)
    (hi₀ : Visits (cfg.val i₀) k₀ r₀) (hj₀ : Visits (cfg.val j₀) k₀ r₀) :
    let cfg' := swapPrefix cfg k₀ r₀ i₀ j₀ hi₀ hj₀
    let τ := Equiv.swap i₀ j₀
    (∀ (k : Fin K), k < k₀ → ∀ (r : ℕ) (m : Fin N),
      Visits (cfg'.val m) k r ↔ Visits (cfg.val (τ m)) k r) ∧
    (∀ (r : ℕ), r < r₀ → ∀ (m : Fin N),
      Visits (cfg'.val m) k₀ r ↔ Visits (cfg.val (τ m)) k₀ r) ∧
    (∀ (m : Fin N), Visits (cfg'.val m) k₀ r₀ ↔ Visits (cfg.val m) k₀ r₀) := by
  intro cfg' τ
  refine ⟨fun k hk r m ↦ ?_, fun r hr m ↦ ?_, fun m ↦ ?_⟩
  · simp [Visits, cfg', swapPrefix, PathConfig.val, le_of_lt hk, hk, τ]
  · have h1 : k₀.castSucc.1 ≤ k₀.1 := by simp
    have h2 : ¬ k₀.succ.1 ≤ k₀.1 := by simp
    simp only [Visits, cfg', swapPrefix, PathConfig.val, h1, h2, ↓reduceIte, τ]
    by_cases hm1 : m = i₀
    · rw [hm1, Equiv.swap_apply_left]
      exact ⟨fun h ↦ ⟨h.1, le_trans (le_of_lt hr) hj₀.2⟩,
        fun h ↦ ⟨h.1, le_trans (le_of_lt hr) hi₀.2⟩⟩
    · by_cases hm2 : m = j₀
      · rw [hm2, Equiv.swap_apply_right]
        exact ⟨fun h ↦ ⟨h.1, le_trans (le_of_lt hr) hi₀.2⟩,
          fun h ↦ ⟨h.1, le_trans (le_of_lt hr) hj₀.2⟩⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2]
  · have h1 : k₀.castSucc.1 ≤ k₀.1 := by simp
    have h2 : ¬ k₀.succ.1 ≤ k₀.1 := by simp
    simp only [Visits, cfg', swapPrefix, PathConfig.val, h1, h2, ↓reduceIte]
    by_cases hm1 : m = i₀
    · rw [hm1, Equiv.swap_apply_left]; exact ⟨fun _ ↦ hi₀, fun _ ↦ ⟨hj₀.1, hi₀.2⟩⟩
    · by_cases hm2 : m = j₀
      · rw [hm2, Equiv.swap_apply_right]; exact ⟨fun _ ↦ hj₀, fun _ ↦ ⟨hi₀.1, hj₀.2⟩⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hm1 hm2]

private lemma sum_eq_zero_of_sign_reversing_involution {α : Type*}
    (s : Finset α) (f : α → α) (g : α → ℝ)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinvol : ∀ x ∈ s, f (f x) = x)
    (hneg : ∀ x ∈ s, g (f x) = -g x) :
    ∑ x ∈ s, g x = 0 := by
  have hbij : ∑ x ∈ s, g (f x) = ∑ x ∈ s, g x :=
    Finset.sum_nbij' f f hmem hmem hinvol hinvol (fun _ _ ↦ rfl)
  have hsum_neg : ∑ x ∈ s, g (f x) = -∑ x ∈ s, g x := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl hneg
  linarith

/-- Lindström–Gessel–Viennot determinant formula for the number of SSYTs of shape `sh`. -/
theorem card_ssyt_eq_det_choose {K N : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K)
    {sh : Fin N → ℕ} (hsh : Antitone sh) :
    (Fintype.card { T : SSYT K N // T.shape = sh } : ℝ) =
      (Matrix.of fun i j : Fin N ↦
        (Nat.choose (sh i + (N - 1 - i.1) + (K - N) + j.1) (K - 1) : ℝ)).det := by
  rw [Matrix.det_apply]
  have hrow : ∀ σ : Equiv.Perm (Fin N),
      (∏ i : Fin N, (Nat.choose (sh i + (N - 1 - i.1) + (K - N) + (σ i).1) (K - 1) : ℝ)) =
      (Fintype.card (∀ i : Fin N,
        LatticePath K (N - 1 - (σ i).1) (sh i + (N - 1 - i.1))) : ℝ) := fun σ ↦ by
    rw [Fintype.card_pi, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [card_latticePath_shift hN hNK (sh i + (N - 1 - i.1)) (σ i)]
  have hdet : (∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
        ∏ i : Fin N, (Nat.choose (sh i + (N - 1 - i.1) + (K - N) + (σ i).1) (K - 1) : ℝ)) =
      ∑ cfg : PathConfig K N sh, ((Equiv.Perm.sign cfg.1 : ℤ) : ℝ) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    change Equiv.Perm.sign σ • _ = ∑ _y, ((Equiv.Perm.sign σ : ℤ) : ℝ)
    rw [hrow σ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Units.smul_def, zsmul_eq_mul,
      mul_comm]
  rw [show (∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
        ∏ i : Fin N, (Matrix.of fun i j : Fin N ↦
          (Nat.choose (sh i + (N - 1 - i.1) + (K - N) + j.1) (K - 1) : ℝ)) (σ i) i) =
      ∑ σ : Equiv.Perm (Fin N), Equiv.Perm.sign σ •
        ∏ i : Fin N, (Nat.choose (sh i + (N - 1 - i.1) + (K - N) + (σ i).1) (K - 1) : ℝ) by
      refine (Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin N))) _).symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Matrix.of_apply]
      congr 1
      refine (Equiv.prod_comp σ _).symm.trans (Finset.prod_congr rfl fun i _ ↦ ?_)
      simp]
  rw [hdet]
  have hdec : DecidablePred (IsNonInter (K := K) (N := N) (sh := sh)) := fun cfg ↦
    decidable_of_iff _ (isNonInter_iff_strict hsh cfg).symm
  have hsplit : (∑ cfg : PathConfig K N sh, ((Equiv.Perm.sign cfg.1 : ℤ) : ℝ)) =
      (∑ cfg ∈ Finset.univ.filter (IsNonInter (K := K) (N := N) (sh := sh)),
        ((Equiv.Perm.sign cfg.1 : ℤ) : ℝ)) +
      (∑ cfg ∈ Finset.univ.filter (fun c ↦ ¬ IsNonInter (K := K) (N := N) (sh := sh) c),
        ((Equiv.Perm.sign cfg.1 : ℤ) : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
  rw [hsplit]
  have hnoninter : (∑ cfg ∈ Finset.univ.filter (IsNonInter (K := K) (N := N) (sh := sh)),
        ((Equiv.Perm.sign cfg.1 : ℤ) : ℝ)) =
      (Fintype.card { T : SSYT K N // T.shape = sh } : ℝ) := by
    have h1 : ∀ cfg ∈ Finset.univ.filter (IsNonInter (K := K) (N := N) (sh := sh)),
        ((Equiv.Perm.sign cfg.1 : ℤ) : ℝ) = 1 := fun cfg hcfg ↦ by
      rw [nonInter_perm_eq_one hsh (Finset.mem_filter.mp hcfg).2]; simp
    rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← Fintype.card_subtype,
      Fintype.card_congr ((nonInterEquivTuple hsh).trans (ssytEquivNonInterPaths sh).symm)]
  have hinter_zero : (∑ cfg ∈ Finset.univ.filter
        (fun c ↦ ¬ IsNonInter (K := K) (N := N) (sh := sh) c),
      ((Equiv.Perm.sign cfg.1 : ℤ) : ℝ)) = 0 := by
    let S := Finset.univ.filter (fun c ↦ ¬ IsNonInter (K := K) (N := N) (sh := sh) c)
    let f : PathConfig K N sh → PathConfig K N sh := fun cfg ↦
      if h : ¬ IsNonInter cfg then
        let hcan := exists_canon_inter hN hsh h
        let k₀ := Classical.choose hcan
        let hr₀ := Classical.choose_spec hcan
        let r₀ := Classical.choose hr₀
        let hi₀ := Classical.choose_spec hr₀
        let i₀ := Classical.choose hi₀
        let hj₀ := Classical.choose_spec hi₀
        let j₀ := Classical.choose hj₀
        let hp := Classical.choose_spec hj₀
        swapPrefix cfg k₀ r₀.1 i₀ j₀ hp.2.1 hp.2.2.1
      else cfg
    have hcanon_uniq : ∀ (cfg : PathConfig K N sh) (k₁ k₂ : Fin K)
        (r₁ r₂ : Fin (sh ⟨0, hN⟩ + N + 1)) (i₁ j₁ i₂ j₂ : Fin N),
        i₁ < j₁ → Visits (cfg.val i₁) k₁ r₁.1 → Visits (cfg.val j₁) k₁ r₁.1 →
        (∀ k < k₁, ∀ r i j, i ≠ j → ¬ (Visits (cfg.val i) k r ∧ Visits (cfg.val j) k r)) →
        (∀ r < r₁.1, ∀ i j, i ≠ j → ¬ (Visits (cfg.val i) k₁ r ∧ Visits (cfg.val j) k₁ r)) →
        (∀ i, Visits (cfg.val i) k₁ r₁.1 → i₁ ≤ i) →
        (∀ j, i₁ < j → Visits (cfg.val j) k₁ r₁.1 → j₁ ≤ j) →
        i₂ < j₂ → Visits (cfg.val i₂) k₂ r₂.1 → Visits (cfg.val j₂) k₂ r₂.1 →
        (∀ k < k₂, ∀ r i j, i ≠ j → ¬ (Visits (cfg.val i) k r ∧ Visits (cfg.val j) k r)) →
        (∀ r < r₂.1, ∀ i j, i ≠ j → ¬ (Visits (cfg.val i) k₂ r ∧ Visits (cfg.val j) k₂ r)) →
        (∀ i, Visits (cfg.val i) k₂ r₂.1 → i₂ ≤ i) →
        (∀ j, i₂ < j → Visits (cfg.val j) k₂ r₂.1 → j₂ ≤ j) →
        k₁ = k₂ ∧ r₁ = r₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
      intro cfg k₁ k₂ r₁ r₂ i₁ j₁ i₂ j₂ hlt1 vi1 vj1 hk1 hr1 hi1 hj1 hlt2 vi2 vj2 hk2 hr2 hi2 hj2
      have hk : k₁ = k₂ := le_antisymm
        (le_of_not_gt fun h ↦ hk1 k₂ h r₂.1 i₂ j₂ (ne_of_lt hlt2) ⟨vi2, vj2⟩)
        (le_of_not_gt fun h ↦ hk2 k₁ h r₁.1 i₁ j₁ (ne_of_lt hlt1) ⟨vi1, vj1⟩)
      subst hk
      have hr : r₁ = r₂ := Fin.ext <| le_antisymm
        (le_of_not_gt fun h ↦ hr1 r₂.1 h i₂ j₂ (ne_of_lt hlt2) ⟨vi2, vj2⟩)
        (le_of_not_gt fun h ↦ hr2 r₁.1 h i₁ j₁ (ne_of_lt hlt1) ⟨vi1, vj1⟩)
      subst hr
      have hi : i₁ = i₂ := le_antisymm (hi1 i₂ vi2) (hi2 i₁ vi1)
      subst hi
      have hj : j₁ = j₂ := le_antisymm (hj1 j₂ hlt2 vj2) (hj2 j₁ hlt1 vj1)
      exact ⟨rfl, rfl, rfl, hj⟩
    have hf_props : ∀ cfg ∈ S, f cfg ∈ S ∧ f (f cfg) = cfg ∧
        ((Equiv.Perm.sign (f cfg).1 : ℤ) : ℝ) = -((Equiv.Perm.sign cfg.1 : ℤ) : ℝ) := by
      intro cfg hcfg
      have hint : ¬ IsNonInter cfg := (Finset.mem_filter.mp hcfg).2
      have hcan := exists_canon_inter hN hsh hint
      set k₀ := Classical.choose hcan
      have hr₀ := Classical.choose_spec hcan
      set r₀ := Classical.choose hr₀
      have hi₀ := Classical.choose_spec hr₀
      set i₀ := Classical.choose hi₀
      have hj₀ := Classical.choose_spec hi₀
      set j₀ := Classical.choose hj₀
      have hp := Classical.choose_spec hj₀
      have hf_eq : f cfg = swapPrefix cfg k₀ r₀.1 i₀ j₀ hp.2.1 hp.2.2.1 := dite_eq_left hint
      have hvis := swapPrefix_visits cfg k₀ r₀.1 i₀ j₀ hp.2.1 hp.2.2.1
      set cfg' := swapPrefix cfg k₀ r₀.1 i₀ j₀ hp.2.1 hp.2.2.1
      have hvi' : Visits (cfg'.val i₀) k₀ r₀.1 := (hvis.2.2 i₀).mpr hp.2.1
      have hvj' : Visits (cfg'.val j₀) k₀ r₀.1 := (hvis.2.2 j₀).mpr hp.2.2.1
      have hint' : ¬ IsNonInter cfg' := fun hni' ↦ hni' k₀ r₀.1 i₀ j₀ (ne_of_lt hp.1) ⟨hvi', hvj'⟩
      have hmem' : f cfg ∈ S := by
        rw [hf_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hint'⟩
      have hsign : ((Equiv.Perm.sign (f cfg).1 : ℤ) : ℝ) =
          -((Equiv.Perm.sign cfg.1 : ℤ) : ℝ) := by
        rw [hf_eq]; change ((Equiv.Perm.sign (cfg.1 * Equiv.swap i₀ j₀) : ℤ) : ℝ) = _
        rw [map_mul, Equiv.Perm.sign_swap (ne_of_lt hp.1)]; simp
      have hinvol : f (f cfg) = cfg := by
        rw [hf_eq]
        have hcan' := exists_canon_inter hN hsh hint'
        set k₁ := Classical.choose hcan'
        have hr₁ := Classical.choose_spec hcan'
        set r₁ := Classical.choose hr₁
        have hi₁ := Classical.choose_spec hr₁
        set i₁ := Classical.choose hi₁
        have hj₁ := Classical.choose_spec hi₁
        set j₁ := Classical.choose hj₁
        have hp' := Classical.choose_spec hj₁
        have hf_eq' : f cfg' = swapPrefix cfg' k₁ r₁.1 i₁ j₁ hp'.2.1 hp'.2.2.1 := dite_eq_left hint'
        have heq_tuple := hcanon_uniq cfg' k₀ k₁ r₀ r₁ i₀ j₀ i₁ j₁
          hp.1 hvi' hvj'
          (fun k hk r a b hab ⟨ha, hb⟩ ↦
            hp.2.2.2.1 k hk r (Equiv.swap i₀ j₀ a) (Equiv.swap i₀ j₀ b)
              (fun h ↦ hab ((Equiv.swap i₀ j₀).injective h))
              ⟨(hvis.1 k hk r a).mp ha, (hvis.1 k hk r b).mp hb⟩)
          (fun r hr a b hab ⟨ha, hb⟩ ↦
            hp.2.2.2.2.1 r hr (Equiv.swap i₀ j₀ a) (Equiv.swap i₀ j₀ b)
              (fun h ↦ hab ((Equiv.swap i₀ j₀).injective h))
              ⟨(hvis.2.1 r hr a).mp ha, (hvis.2.1 r hr b).mp hb⟩)
          (fun a ha ↦ hp.2.2.2.2.2.1 a ((hvis.2.2 a).mp ha))
          (fun b hb hbv ↦ hp.2.2.2.2.2.2 b hb ((hvis.2.2 b).mp hbv))
          hp'.1 hp'.2.1 hp'.2.2.1 hp'.2.2.2.1 hp'.2.2.2.2.1 hp'.2.2.2.2.2.1 hp'.2.2.2.2.2.2
        rcases heq_tuple with ⟨hk_eq, hr_eq, hi_eq, hj_eq⟩
        rw [hf_eq']
        refine pathConfig_ext ?_ fun m t ↦ ?_
        · change cfg.1 * Equiv.swap i₀ j₀ * Equiv.swap i₁ j₁ = cfg.1
          rw [← hi_eq, ← hj_eq, mul_assoc, Equiv.swap_mul_self, mul_one]
        · change (if t.1 ≤ k₁.1 then cfg'.val (Equiv.swap i₁ j₁ m) t else cfg'.val m t) = _
          rw [← hk_eq, ← hi_eq, ← hj_eq]
          by_cases ht : t.1 ≤ k₀.1
          · simp only [ht, ↓reduceIte, cfg', swapPrefix, PathConfig.val]
            have hsw : (Equiv.swap i₀ j₀) ((Equiv.swap i₀ j₀) m) = m :=
              congrArg (fun τ : Equiv.Perm (Fin N) ↦ τ m) (Equiv.swap_mul_self i₀ j₀)
            rw [hsw]
          · simp only [ht, ↓reduceIte, cfg', swapPrefix, PathConfig.val]
      exact ⟨hmem', hinvol, hsign⟩
    exact sum_eq_zero_of_sign_reversing_involution S f (fun c ↦ ((Equiv.Perm.sign c.1 : ℤ) : ℝ))
      (fun c hc ↦ (hf_props c hc).1) (fun c hc ↦ (hf_props c hc).2.1)
      (fun c hc ↦ (hf_props c hc).2.2)
  rw [hnoninter, hinter_zero, add_zero]

end LGVDeterminant

/-! ### 3. Pascal Column Reduction and Vandermonde Determinant -/

section VandermondeReduction

/-- Iterated finite-difference Pascal identity:
`∑_{r=0}^j C(n + r, m) * (-1)^(j - r) * C(j, r) = C(n, m - j)` for `j ≤ m`. -/
private lemma sum_choose_pascal_reduction (j : ℕ) : ∀ (n m : ℕ), j ≤ m →
    ∑ r ∈ Finset.range (j + 1),
      (Nat.choose (n + r) m : ℝ) * ((-1 : ℝ) ^ (j - r) * (Nat.choose j r : ℝ)) =
    (Nat.choose n (m - j) : ℝ) := by
  induction j with
  | zero => intro n m _; simp
  | succ j ih =>
    intro n m hjm
    have hdiff : (Nat.choose (n + 1) (m - j) : ℝ) - (Nat.choose n (m - j) : ℝ) =
        (Nat.choose n (m - (j + 1)) : ℝ) := by
      have hm1 : m - j = (m - (j + 1)) + 1 := by omega
      rw [hm1, Nat.choose_succ_succ n (m - (j + 1)), Nat.cast_add]; ring
    rw [← hdiff, ← ih (n + 1) m (by omega), ← ih n m (by omega)]
    rw [Finset.sum_range_succ (fun r ↦ (Nat.choose (n + r) m : ℝ) *
          ((-1 : ℝ) ^ (j + 1 - r) * (Nat.choose (j + 1) r : ℝ))),
        Finset.sum_range_succ' (fun r ↦ (Nat.choose (n + r) m : ℝ) *
          ((-1 : ℝ) ^ (j + 1 - r) * (Nat.choose (j + 1) r : ℝ)))]
    rw [Finset.sum_range_succ (fun r ↦ (Nat.choose (n + 1 + r) m : ℝ) *
          ((-1 : ℝ) ^ (j - r) * (Nat.choose j r : ℝ))),
        Finset.sum_range_succ' (fun r ↦ (Nat.choose (n + r) m : ℝ) *
          ((-1 : ℝ) ^ (j - r) * (Nat.choose j r : ℝ)))]
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
      Nat.add_zero, Nat.sub_zero, Nat.choose_zero_right]
    have hmid : ∑ r ∈ Finset.range j,
        ((Nat.choose (n + (r + 1)) m : ℝ) *
          ((-1 : ℝ) ^ (j + 1 - (r + 1)) * (Nat.choose (j + 1) (r + 1) : ℝ))) =
        (∑ r ∈ Finset.range j, (Nat.choose (n + 1 + r) m : ℝ) *
          ((-1 : ℝ) ^ (j - r) * (Nat.choose j r : ℝ))) -
        (∑ r ∈ Finset.range j, (Nat.choose (n + (r + 1)) m : ℝ) *
          ((-1 : ℝ) ^ (j - (r + 1)) * (Nat.choose j (r + 1) : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrj : r < j := Finset.mem_range.mp hr
      have hpow : (-1 : ℝ) ^ (j - r) = -((-1 : ℝ) ^ (j - (r + 1))) := by
        rw [show j - r = (j - (r + 1)) + 1 by omega, pow_succ]; ring
      rw [show n + 1 + r = n + (r + 1) by omega, show j + 1 - (r + 1) = j - r by omega,
        Nat.choose_succ_succ j r, Nat.cast_add, hpow]
      ring
    rw [hmid, show n + 1 + j = n + (j + 1) by omega, pow_succ]
    ring

/-- Falling-factorial factorization of `C(h + α, α + d)`. -/
private lemma choose_add_eq_falling (h α d : ℕ) :
    (Nat.choose (h + α) (α + d) : ℝ) =
      (Nat.choose (h + α) α : ℝ) * ((α.factorial : ℝ) / ((α + d).factorial : ℝ)) *
        ∏ m ∈ Finset.range d, ((h : ℝ) - (m : ℝ)) := by
  induction d with
  | zero =>
    have hne : (α.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero α)
    simp [div_self hne]
  | succ d ih =>
    have hstep : (Nat.choose (h + α) (α + d + 1) : ℝ) * ((α + d + 1 : ℕ) : ℝ) =
        (Nat.choose (h + α) (α + d) : ℝ) * ((h : ℝ) - (d : ℝ)) := by
      by_cases hdh : d ≤ h
      · have hnat := Nat.choose_succ_right_eq (h + α) (α + d)
        have hsub : h + α - (α + d) = h - d := by omega
        rw [hsub] at hnat
        have hcast : ((Nat.choose (h + α) (α + d + 1) * (α + d + 1) : ℕ) : ℝ) =
            ((Nat.choose (h + α) (α + d) * (h - d) : ℕ) : ℝ) := congrArg Nat.cast hnat
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hdh] at hcast
        exact hcast
      · have h1 : Nat.choose (h + α) (α + d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : Nat.choose (h + α) (α + d) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2]
    have hne1 : ((α + d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    have hfac : ((α + d + 1).factorial : ℝ) =
        ((α + d + 1 : ℕ) : ℝ) * ((α + d).factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [show α + (d + 1) = α + d + 1 by omega]
    have hdiv : (Nat.choose (h + α) (α + d + 1) : ℝ) =
        (Nat.choose (h + α) (α + d) : ℝ) * ((h : ℝ) - (d : ℝ)) / ((α + d + 1 : ℕ) : ℝ) :=
      eq_div_of_mul_eq hne1 hstep
    rw [hdiv, ih, Finset.prod_range_succ, hfac]
    field_simp [hne1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α + d))]

/-- Exact Vandermonde determinant formula for the number of SSYTs of shape `sh`. -/
theorem card_ssyt_eq_vandermonde {K N : ℕ} (hN : 1 ≤ N) (hNK : N ≤ K)
    {sh : Fin N → ℕ} (hsh : Antitone sh) :
    (Fintype.card { T : SSYT K N // T.shape = sh } : ℝ) =
      (Equiv.Perm.sign (Fin.revPerm (n := N)) : ℝ) *
        (∏ j ∈ Finset.range N, (((K - N).factorial : ℝ) / ((K - 1 - j).factorial : ℝ))) *
        (Matrix.vandermonde (fun i : Fin N ↦ ((sh i + (N - 1 - i.1) : ℕ) : ℝ))).det *
        ∏ i : Fin N, ((Nat.choose (sh i + (N - 1 - i.1) + (K - N)) (K - N) : ℕ) : ℝ) := by
  rw [card_ssyt_eq_det_choose hN hNK hsh]
  let h : Fin N → ℕ := fun i ↦ sh i + (N - 1 - i.1)
  let α : ℕ := K - N
  let M : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ (Nat.choose (h i + α + j.1) (K - 1) : ℝ)
  let U₁ : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun r j ↦ if r.1 ≤ j.1 then (-1 : ℝ) ^ (j.1 - r.1) * (Nat.choose j.1 r.1 : ℝ) else 0
  have hU₁_tri : U₁.IsUpperTriangular := fun i j hij ↦ by
    have hij' : j.1 < i.1 := hij
    simp only [U₁, Matrix.of_apply, show ¬ i.1 ≤ j.1 by omega, ↓reduceIte]
  have hU₁_det : U₁.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU₁_tri]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U₁]
  let M₂ : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ (Nat.choose (h i + α) (K - 1 - j.1) : ℝ)
  have hMU₁ : M * U₁ = M₂ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [M, U₁, M₂, Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun r ↦ (Nat.choose (h i + α + r) (K - 1) : ℝ) *
      if r ≤ j.1 then (-1 : ℝ) ^ (j.1 - r) * (Nat.choose j.1 r : ℝ) else 0)]
    have htr : ∑ r ∈ Finset.range N, (Nat.choose (h i + α + r) (K - 1) : ℝ) *
        (if r ≤ j.1 then (-1 : ℝ) ^ (j.1 - r) * (Nat.choose j.1 r : ℝ) else 0) =
        ∑ r ∈ Finset.range (j.1 + 1), (Nat.choose (h i + α + r) (K - 1) : ℝ) *
          ((-1 : ℝ) ^ (j.1 - r) * (Nat.choose j.1 r : ℝ)) := by
      rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt j.2))]
      · refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hr), ↓reduceIte]
      · intro r _ hnot
        have hgt : ¬ r ≤ j.1 := fun hle ↦ hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp [hgt]
    rw [htr, sum_choose_pascal_reduction j.1 (h i + α) (K - 1) (by omega)]
  let M₃ : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i d ↦ (Nat.choose (h i + α) (α + d.1) : ℝ)
  have hM₃_sub : M₃ = M₂.submatrix id Fin.revPerm := by
    ext i d; simp only [M₃, M₂, Matrix.submatrix_apply, Matrix.of_apply, id_eq, Fin.revPerm_apply,
      Fin.val_rev]
    have := d.2; congr 2; omega
  have hM₂_det : M₂.det = (Equiv.Perm.sign (Fin.revPerm (n := N)) : ℝ) * M₃.det := by
    rw [hM₃_sub, Matrix.det_permute' Fin.revPerm M₂, ← mul_assoc]
    have hsq : ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℝ) *
        ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := N))) with h | h <;> simp [h]
    rw [hsq, one_mul]
  let p : Fin N → ℝ[X] := fun d ↦ ∏ m ∈ Finset.range d.1, (Polynomial.X - Polynomial.C (m : ℝ))
  have hp_monic : ∀ d : Fin N, (p d).Monic := fun d ↦
    Polynomial.monic_prod_of_monic _ _ fun m _ ↦ Polynomial.monic_X_sub_C (m : ℝ)
  have hp_deg : ∀ d : Fin N, (p d).natDegree = d.1 := fun d ↦ by
    dsimp only [p]
    rw [Polynomial.natDegree_prod_of_monic (f := fun m : ℕ ↦ Polynomial.X - Polynomial.C (m : ℝ))
      _ (fun m _ ↦ Polynomial.monic_X_sub_C (m : ℝ))]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul,
      mul_one]
  let F : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i d ↦ (p d).eval (h i : ℝ)
  have hM₃_fac : M₃ =
      Matrix.diagonal (fun i : Fin N ↦ (Nat.choose (h i + α) α : ℝ)) * F *
        Matrix.diagonal (fun d : Fin N ↦ (α.factorial : ℝ) / ((α + d.1).factorial : ℝ)) := by
    ext i d
    simp only [M₃, F, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply]
    rw [choose_add_eq_falling (h i) α d.1]
    have hev : (p d).eval (h i : ℝ) = ∏ m ∈ Finset.range d.1, ((h i : ℝ) - (m : ℝ)) := by
      simp [p, Polynomial.eval_prod]
    rw [hev]; ring
  have hF_det : F.det = (Matrix.vandermonde (fun i : Fin N ↦ (h i : ℝ))).det :=
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ p hp_deg hp_monic).symm
  have hcol_prod : (∏ d : Fin N, ((α.factorial : ℝ) / ((α + d.1).factorial : ℝ))) =
      ∏ j ∈ Finset.range N, ((α.factorial : ℝ) / ((K - 1 - j).factorial : ℝ)) := by
    rw [← Equiv.prod_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.val_rev]
    rw [Fin.prod_univ_eq_prod_range
      (fun j ↦ ((α.factorial : ℝ) / ((α + (N - (j + 1))).factorial : ℝ)))]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : j < N := Finset.mem_range.mp hj
    congr 3; omega
  have hM_det : M.det = M₂.det := by rw [← hMU₁, Matrix.det_mul, hU₁_det, mul_one]
  change M.det = _
  rw [hM_det, hM₂_det, hM₃_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_diagonal, hF_det, hcol_prod]
  ring

end VandermondeReduction

/-! ### 4. Assembly of the Meixner Combinatorial Identity -/

section MeixnerIdentity

private lemma directedLastPassageTime_matWeights_eq_rskFirstRow {M N : ℕ}
    (hM : 0 < M) (hN : 0 < N) (A : Fin M → Fin N → ℕ) :
    directedLastPassageTime (matWeights A) M N =
      (((rskEquiv M N A).1.1.shape ⟨0, hN⟩ : ℕ) : ℝ) := by
  have hW : matWeights A =
      fun i j ↦ if hi : 1 ≤ i ∧ i ≤ M then if hj : 1 ≤ j ∧ j ≤ N then
        (A ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ : ℝ) else 0 else 0 := by
    funext i j; rw [matWeights_def]
    split_ifs <;> first | rfl | omega
  rw [hW, rskEquiv_firstRow_eq_directedLastPassageTime hM hN A]

private lemma sum_rev_fin (N : ℕ) : ∑ i : Fin N, (N - 1 - i.1) = N * (N - 1) / 2 := by
  rw [← Equiv.sum_comp Fin.revPerm]
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have h1 : ∀ i : Fin N, N - 1 - (N - (i.1 + 1)) = i.1 := fun i ↦ by have := i.2; omega
  simp_rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ k)]
  exact Finset.sum_range_id N

private lemma strictAnti_lower_bound {N : ℕ} {h : Fin N → ℕ} (hh : StrictAnti h) :
    ∀ i : Fin N, N - 1 - i.1 ≤ h i := by
  intro i
  suffices ∀ d (i : Fin N), N - 1 - i.1 = d → d ≤ h i from this (N - 1 - i.1) i rfl
  intro d; induction d with
  | zero => intro _ _; exact Nat.zero_le _
  | succ d ih =>
    intro i hi
    have hi1 : i.1 + 1 < N := by have := i.2; omega
    have hlt : h ⟨i.1 + 1, hi1⟩ < h i := hh (Fin.lt_def.mpr (Nat.lt_succ_self i.1))
    have hih := ih ⟨i.1 + 1, hi1⟩ (by dsimp; omega)
    omega

private lemma strictAnti_upper_bound {N L : ℕ} {h : Fin N → Fin (L + N)} (hh : StrictAnti h) :
    ∀ i : Fin N, (h i).1 + i.1 ≤ L + N - 1 := by
  rintro ⟨m, hm⟩
  induction m with
  | zero => have := (h ⟨0, hm⟩).2; dsimp only; omega
  | succ m ih =>
    have hlt : (h ⟨m + 1, hm⟩).1 < (h ⟨m, by omega⟩).1 :=
      hh (Fin.mk_lt_mk.mpr (Nat.lt_succ_self m))
    have hih := ih (by omega); dsimp only at hih ⊢; omega

/-- Bijection between antitone shapes bounded by `L` and strictly decreasing `Fin N → Fin (L+N)`. -/
private def shapeEquivStrictAnti (N L : ℕ) :
    { sh : Fin N → Fin (L + 1) // Antitone sh } ≃
      { h : Fin N → Fin (L + N) // StrictAnti h } where
  toFun sh :=
    ⟨fun i ↦ ⟨(sh.1 i).1 + (N - 1 - i.1), by have := (sh.1 i).2; have := i.2; omega⟩,
      fun i j hij ↦ by
        have hle : (sh.1 j).1 ≤ (sh.1 i).1 := sh.2 (le_of_lt hij)
        have hij' : i.1 < j.1 := hij; have := j.2
        exact Fin.mk_lt_mk.mpr (by omega)⟩
  invFun h :=
    ⟨fun i ↦ ⟨(h.1 i).1 - (N - 1 - i.1), by
        have hu := strictAnti_upper_bound h.2 i; have := i.2; omega⟩,
      fun i j hij ↦ by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · exact le_rfl
        · have hl := strictAnti_lower_bound (h := fun x ↦ (h.1 x).1) (fun a b hab ↦ h.2 hab) j
          have hdiff : ∀ (a b : Fin N), a < b → (h.1 b).1 + (b.1 - a.1) ≤ (h.1 a).1 := by
            intro a b hab
            suffices ∀ d (a b : Fin N), b.1 = a.1 + d → (h.1 b).1 + d ≤ (h.1 a).1 from
              this (b.1 - a.1) a b (by have : a.1 < b.1 := hab; omega)
            intro d; induction d with
            | zero => intro a b heq; rw [Fin.ext heq]; simp
            | succ d ih =>
              intro a b heq
              have hlt' : (h.1 b).1 < (h.1 ⟨a.1 + d, by have := b.2; omega⟩).1 :=
                h.2 (Fin.lt_def.mpr (by dsimp; omega))
              have := ih a ⟨a.1 + d, by have := b.2; omega⟩ rfl; omega
          have hd := hdiff i j hlt
          have hlt' : i.1 < j.1 := hlt; have := j.2
          exact Fin.mk_le_mk.mpr (by omega)⟩
  left_inv sh := Subtype.ext <| funext fun i ↦ Fin.ext (by dsimp; omega)
  right_inv h := Subtype.ext <| funext fun i ↦ Fin.ext <| by
    have hl := strictAnti_lower_bound (h := fun x ↦ (h.1 x).1) (fun a b hab ↦ h.2 hab) i
    dsimp; omega

private lemma orderIsoOfFin_unique {α : Type*} [LinearOrder α] {N : ℕ}
    {s : Finset α} (hs : s.card = N) (g : Fin N → α) (hg : StrictMono g)
    (himg : Finset.univ.image g = s) :
    ∀ i : Fin N, (s.orderIsoOfFin hs i).1 = g i := by
  let e : Fin N ≃o s := s.orderIsoOfFin hs
  let f : Fin N → Fin N := fun i ↦
    e.symm ⟨g i, himg ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)⟩
  have hf_mono : StrictMono f := fun a b hab ↦ e.symm.strictMono (hg hab)
  let σ : Equiv.Perm (Fin N) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_mono.injective)
  have h1 : σ = 1 := perm_eq_one_of_strictMono fun a b hab ↦ hf_mono hab
  intro i
  have hfi : f i = i := by
    have := congrArg (fun τ : Equiv.Perm (Fin N) ↦ τ i) h1
    simpa [σ] using this
  change (e i).1 = g i
  conv_lhs => rw [← hfi]
  simp [f]

/-- Symmetrization bijection: `(h, σ) ↦ h ∘ σ` identifies strictly decreasing `N`-tuples times
permutations with injective `N`-tuples in `Fin (L + N)`. -/
private noncomputable def strictAntiPermEquivInjective (N L : ℕ) :
    { h : Fin N → Fin (L + N) // StrictAnti h } × Equiv.Perm (Fin N) ≃
      { f : Fin N → Fin (L + N) // Function.Injective f } where
  toFun hσ := ⟨hσ.1.1 ∘ hσ.2, hσ.1.2.injective.comp hσ.2.injective⟩
  invFun f :=
    let s : Finset (Fin (L + N)) := Finset.univ.image f.1
    have hs : s.card = N := by rw [Finset.card_image_of_injective _ f.2, Finset.card_fin]
    let e : Fin N ≃o s := s.orderIsoOfFin hs
    let h : Fin N → Fin (L + N) := fun i ↦ (e (Fin.revPerm i)).1
    have hh : StrictAnti h := fun i j hij ↦ by
      have hrev : Fin.revPerm j < Fin.revPerm i := Fin.rev_lt_rev.mpr hij
      exact e.strictMono hrev
    let σFun : Fin N → Fin N := fun i ↦
      Fin.revPerm (e.symm ⟨f.1 i, Finset.mem_image_of_mem f.1 (Finset.mem_univ i)⟩)
    have hσ_inj : Function.Injective σFun := fun i j hij ↦ by
      have h1 := Fin.revPerm.injective hij
      have h2 := e.symm.injective h1
      exact f.2 (congrArg Subtype.val h2)
    ⟨⟨h, hh⟩, Equiv.ofBijective σFun (Finite.injective_iff_bijective.mp hσ_inj)⟩
  left_inv hσ := by
    rcases hσ with ⟨⟨h, hh⟩, σ⟩
    let f : Fin N → Fin (L + N) := h ∘ σ
    let s : Finset (Fin (L + N)) := Finset.univ.image f
    have hs : s.card = N := by
      rw [Finset.card_image_of_injective _ (hh.injective.comp σ.injective), Finset.card_fin]
    have himg : Finset.univ.image (fun i : Fin N ↦ h (Fin.revPerm i)) = s := by
      ext x; simp only [s, f, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨σ.symm (Fin.revPerm i), by
            simp only [Equiv.apply_symm_apply]; exact hi⟩,
        fun ⟨i, hi⟩ ↦ ⟨Fin.revPerm (σ i), by
          rw [Fin.revPerm_apply, Fin.revPerm_apply, Fin.rev_rev, hi]⟩⟩
    have he_eq : ∀ i : Fin N, (s.orderIsoOfFin hs i).1 = h (Fin.revPerm i) :=
      orderIsoOfFin_unique hs (fun i ↦ h (Fin.revPerm i))
        (fun a b hab ↦ hh (Fin.rev_lt_rev.mpr hab)) himg
    apply Prod.ext
    · apply Subtype.ext; funext i; dsimp only; rw [he_eq]; simp
    · apply Equiv.ext; intro i; dsimp only [Equiv.ofBijective_apply]
      have hval : h (Fin.revPerm ((s.orderIsoOfFin hs).symm
          ⟨f i, Finset.mem_image_of_mem f (Finset.mem_univ i)⟩)) = h (σ i) := by
        rw [← he_eq]; simp [f]
      exact hh.injective hval
  right_inv f := by
    apply Subtype.ext; funext i; dsimp only [Function.comp_apply, Equiv.ofBijective_apply]
    simp

/-- **Meixner Combinatorial Identity** (`HasMeixnerIdentity M N` for `1 ≤ N ≤ M`):
for every `0 < q < 1` and `L : ℕ`, the geometric directed last-passage percolation CDF over
`M × N` nonnegative integer matrices equals the Meixner orthogonal polynomial ensemble sum
`meixnerSum M N q L`. -/
theorem hasMeixnerIdentity {M N : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    HasMeixnerIdentity M N := by
  rw [hasMeixnerIdentity_iff]
  intro q hq0 hq1 L
  rw [meixnerSum_def]
  have hM : 0 < M := by omega
  have hN0 : 0 < N := by omega
  let w : (Fin M → Fin N → ℕ) → ℝ := fun A ↦
    if directedLastPassageTime (matWeights A) M N ≤ (L : ℝ) then
      (1 - q) ^ (M * N) * q ^ (∑ r : Fin M, ∑ c : Fin N, A r c)
    else 0
  have hcond : ∀ A : Fin M → Fin N → ℕ,
      directedLastPassageTime (matWeights A) M N ≤ (L : ℝ) ↔
        (rskEquiv M N A).1.1.shape ⟨0, hN0⟩ ≤ L := fun A ↦ by
    rw [directedLastPassageTime_matWeights_eq_rskFirstRow hM hN0 A, Nat.cast_le]
  have hbound : ∀ A : Fin M → Fin N → ℕ,
      (rskEquiv M N A).1.1.shape ⟨0, hN0⟩ ≤ L → ∀ r c, A r c < N * L + 1 := by
    intro A hle r c
    have hwt_le : (rskEquiv M N A).1.1.weight ≤ N * L := by
      rw [SSYT.weight_eq_sum_shape]
      calc ∑ i : Fin N, (rskEquiv M N A).1.1.shape i
          ≤ ∑ _ : Fin N, L := Finset.sum_le_sum fun i _ ↦
            le_trans ((rskEquiv M N A).1.1.shape_antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))) hle
        _ = N * L := by simp
    have hsum_le : ∑ r' : Fin M, ∑ c' : Fin N, A r' c' ≤ N * L := by
      rwa [← rskEquiv_weight A]
    have hrc_le : A r c ≤ ∑ r' : Fin M, ∑ c' : Fin N, A r' c' :=
      le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ c))
        (Finset.single_le_sum (f := fun r' ↦ ∑ c' : Fin N, A r' c')
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ r))
    omega
  -- Finite support of the `tsum`.
  let S : Finset (Fin M → Fin N → ℕ) :=
    Finset.univ.image (fun B : Fin M → Fin N → Fin (N * L + 1) ↦ fun r c ↦ (B r c).1)
  have hmemS : ∀ A : Fin M → Fin N → ℕ, (∀ r c, A r c < N * L + 1) → A ∈ S := fun A hA ↦
    Finset.mem_image.mpr ⟨fun r c ↦ ⟨A r c, hA r c⟩, Finset.mem_univ _, rfl⟩
  have htsum : (∑' A : Fin M → Fin N → ℕ, w A) =
      ∑ A ∈ S.filter (fun A ↦ (rskEquiv M N A).1.1.shape ⟨0, hN0⟩ ≤ L),
        (1 - q) ^ (M * N) * q ^ (∑ r : Fin M, ∑ c : Fin N, A r c) := by
    rw [tsum_eq_sum (s := S) (fun A hnot ↦ by
      dsimp only [w]; simp only [show ¬ directedLastPassageTime (matWeights A) M N ≤ (L : ℝ) from
        fun h ↦ hnot (hmemS A (hbound A ((hcond A).mp h))), ↓reduceIte])]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun A _ ↦ by dsimp only [w]; simp only [hcond A]
  change (∑' A : Fin M → Fin N → ℕ, w A) = _
  rw [htsum]
  -- Group by RSK shape `sh : { sh : Fin N → Fin (L + 1) // Antitone sh }`.
  let S_L := S.filter (fun A ↦ (rskEquiv M N A).1.1.shape ⟨0, hN0⟩ ≤ L)
  let shapeOf : (Fin M → Fin N → ℕ) → Fin N → ℕ := fun A ↦ (rskEquiv M N A).1.1.shape
  let Shapes : Finset (Fin N → ℕ) :=
    (Finset.univ : Finset { sh : Fin N → Fin (L + 1) // Antitone sh }).image
      (fun sh i ↦ (sh.1 i).1)
  have hmaps : ∀ A ∈ S_L, shapeOf A ∈ Shapes := fun A hA ↦ by
    have hle : (rskEquiv M N A).1.1.shape ⟨0, hN0⟩ ≤ L := (Finset.mem_filter.mp hA).2
    refine Finset.mem_image.mpr ⟨⟨fun i ↦ ⟨shapeOf A i, Nat.lt_succ_of_le
        (le_trans ((rskEquiv M N A).1.1.shape_antitone (Fin.mk_le_mk.mpr (Nat.zero_le i.1))) hle)⟩,
      fun i j hij ↦ Fin.mk_le_mk.mpr ((rskEquiv M N A).1.1.shape_antitone hij)⟩,
      Finset.mem_univ _, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hshape_inj : Function.Injective
      (fun sh : { sh : Fin N → Fin (L + 1) // Antitone sh } ↦ fun i : Fin N ↦ (sh.1 i).1) :=
    fun a b hab ↦ Subtype.ext <| funext fun i ↦ Fin.ext (congrFun hab i)
  rw [Finset.sum_image (fun a _ b _ hab ↦ hshape_inj hab)]
  -- Evaluate each RSK fiber using `card_rskFiber` and `card_ssyt_eq_vandermonde`.
  have hfiber : ∀ sh : { sh : Fin N → Fin (L + 1) // Antitone sh },
      (∑ A ∈ S_L.filter (fun A ↦ shapeOf A = fun i ↦ (sh.1 i).1),
        (1 - q) ^ (M * N) * q ^ (∑ r : Fin M, ∑ c : Fin N, A r c)) =
      (1 - q) ^ (M * N) *
        (∏ j ∈ Finset.range N, (((M - N).factorial : ℝ) /
          ((j.factorial : ℝ) * ((M - N + j).factorial : ℝ)))) *
        (q ^ (∑ i : Fin N, (sh.1 i).1) *
          (Matrix.vandermonde (fun i : Fin N ↦ (((sh.1 i).1 + (N - 1 - i.1) : ℕ) : ℝ))).det ^ 2 *
          ∏ i : Fin N, ((Nat.choose ((sh.1 i).1 + (N - 1 - i.1) + (M - N)) (M - N) : ℕ) : ℝ)) := by
    intro sh
    let sh' : Fin N → ℕ := fun i ↦ (sh.1 i).1
    have hsh'_anti : Antitone sh' := fun i j hij ↦ sh.2 hij
    have hconst : ∀ A ∈ S_L.filter (fun A ↦ shapeOf A = sh'),
        (1 - q) ^ (M * N) * q ^ (∑ r : Fin M, ∑ c : Fin N, A r c) =
        (1 - q) ^ (M * N) * q ^ (∑ i : Fin N, sh' i) := fun A hA ↦ by
      have hshA : (rskEquiv M N A).1.1.shape = sh' := (Finset.mem_filter.mp hA).2
      rw [← rskEquiv_weight A, SSYT.weight_eq_sum_shape, hshA]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hcard : (S_L.filter (fun A ↦ shapeOf A = sh')).card =
        Fintype.card { A : Fin M → Fin N → ℕ // (rskEquiv M N A).1.1.shape = sh' } := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun A ↦ ⟨A.1, (Finset.mem_filter.mp A.2).2⟩
          invFun := fun A ↦ ⟨A.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨hmemS A.1 (hbound A.1 (by rw [A.2]; exact Nat.lt_succ_iff.mp (sh.1 ⟨0, hN0⟩).2)),
             by rw [A.2]; exact Nat.lt_succ_iff.mp (sh.1 ⟨0, hN0⟩).2⟩, A.2⟩⟩
          left_inv := fun _ ↦ Subtype.ext rfl
          right_inv := fun _ ↦ Subtype.ext rfl }
    rw [hcard, card_rskFiber M N sh', Nat.cast_mul,
      card_ssyt_eq_vandermonde hN le_rfl hsh'_anti,
      card_ssyt_eq_vandermonde hN hNM hsh'_anti]
    have hsign_sq : ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℝ) *
        ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := N))) with h | h <;> simp [h]
    have hprod_fac :
        (∏ j ∈ Finset.range N, (((N - N).factorial : ℝ) / ((N - 1 - j).factorial : ℝ))) *
        (∏ j ∈ Finset.range N, (((M - N).factorial : ℝ) / ((M - 1 - j).factorial : ℝ))) =
        ∏ j ∈ Finset.range N, (((M - N).factorial : ℝ) /
          ((j.factorial : ℝ) * ((M - N + j).factorial : ℝ))) := by
      rw [← Finset.prod_mul_distrib, ← Fin.prod_univ_eq_prod_range, ← Equiv.prod_comp Fin.revPerm]
      simp only [Fin.revPerm_apply, Fin.val_rev, Nat.sub_self, Nat.factorial_zero, Nat.cast_one]
      rw [Fin.prod_univ_eq_prod_range (fun j ↦
        (1 / ((N - 1 - (N - (j + 1))).factorial : ℝ)) *
          (((M - N).factorial : ℝ) / ((M - 1 - (N - (j + 1))).factorial : ℝ)))]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj' : j < N := Finset.mem_range.mp hj
      have h1 : N - 1 - (N - (j + 1)) = j := by omega
      have h2 : M - 1 - (N - (j + 1)) = M - N + j := by omega
      rw [h1, h2]; ring
    have hchoose0 :
        (∏ i : Fin N, ((Nat.choose (sh' i + (N - 1 - i.1) + (N - N)) (N - N) : ℕ) : ℝ)) = 1 := by
      simp
    rw [hchoose0, mul_one]
    calc ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℝ) *
            (∏ j ∈ Finset.range N, (((N - N).factorial : ℝ) / ((N - 1 - j).factorial : ℝ))) *
            (Matrix.vandermonde (fun i : Fin N ↦ ((sh' i + (N - 1 - i.1) : ℕ) : ℝ))).det) *
          ((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℝ) *
            (∏ j ∈ Finset.range N, (((M - N).factorial : ℝ) / ((M - 1 - j).factorial : ℝ))) *
            (Matrix.vandermonde (fun i : Fin N ↦ ((sh' i + (N - 1 - i.1) : ℕ) : ℝ))).det *
            ∏ i : Fin N, ((Nat.choose (sh' i + (N - 1 - i.1) + (M - N)) (M - N) : ℕ) : ℝ)) *
          ((1 - q) ^ (M * N) * q ^ (∑ i : Fin N, sh' i))
        = (1 - q) ^ (M * N) *
            (((Equiv.Perm.sign (Fin.revPerm (n := N)) : ℝ) *
              (Equiv.Perm.sign (Fin.revPerm (n := N)) : ℝ)) *
            ((∏ j ∈ Finset.range N, (((N - N).factorial : ℝ) / ((N - 1 - j).factorial : ℝ))) *
              (∏ j ∈ Finset.range N, (((M - N).factorial : ℝ) / ((M - 1 - j).factorial : ℝ))))) *
            (q ^ (∑ i : Fin N, sh' i) *
              (Matrix.vandermonde (fun i : Fin N ↦ ((sh' i + (N - 1 - i.1) : ℕ) : ℝ))).det ^ 2 *
              ∏ i : Fin N, ((Nat.choose (sh' i + (N - 1 - i.1) + (M - N)) (M - N) : ℕ) : ℝ)) := by
          ring
      _ = _ := by rw [hsign_sq, one_mul, hprod_fac]
  simp_rw [hfiber]
  rw [← Finset.mul_sum]
  -- Define the symmetric summand `G` on `Fin N → Fin (L + N)`.
  let G : (Fin N → Fin (L + N)) → ℝ := fun h ↦
    q ^ ((∑ i : Fin N, (h i).1) - N * (N - 1) / 2) *
      (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 *
      ∏ i : Fin N, ((Nat.choose ((h i).1 + (M - N)) (M - N) : ℕ) : ℝ)
  -- Reindex from shapes to strictly decreasing tuples `h`.
  have hsum_anti :
      (∑ sh : { sh : Fin N → Fin (L + 1) // Antitone sh },
        q ^ (∑ i : Fin N, (sh.1 i).1) *
          (Matrix.vandermonde (fun i : Fin N ↦ (((sh.1 i).1 + (N - 1 - i.1) : ℕ) : ℝ))).det ^ 2 *
          ∏ i : Fin N, ((Nat.choose ((sh.1 i).1 + (N - 1 - i.1) + (M - N)) (M - N) : ℕ) : ℝ)) =
      ∑ h : { h : Fin N → Fin (L + N) // StrictAnti h }, G h.1 := by
    refine Fintype.sum_equiv (shapeEquivStrictAnti N L) _ _ fun sh ↦ ?_
    dsimp only [G, shapeEquivStrictAnti, Equiv.coe_fn_mk]
    have hexp : (∑ i : Fin N, ((sh.1 i).1 + (N - 1 - i.1))) - N * (N - 1) / 2 =
        ∑ i : Fin N, (sh.1 i).1 := by
      rw [Finset.sum_add_distrib, sum_rev_fin, Nat.add_sub_cancel]
    rw [hexp]
  -- Symmetrize over permutations `Equiv.Perm (Fin N)`.
  have hG_perm : ∀ (h : Fin N → Fin (L + N)) (σ : Equiv.Perm (Fin N)), G (h ∘ σ) = G h := by
    intro h σ
    dsimp only [G, Function.comp_apply]
    have hsum_eq : ∑ i : Fin N, (h (σ i)).1 = ∑ i : Fin N, (h i).1 :=
      Equiv.sum_comp σ (fun i ↦ (h i).1)
    have hprod_eq :
        (∏ i : Fin N, ((Nat.choose ((h (σ i)).1 + (M - N)) (M - N) : ℕ) : ℝ)) =
        ∏ i : Fin N, ((Nat.choose ((h i).1 + (M - N)) (M - N) : ℕ) : ℝ) :=
      Equiv.prod_comp σ (fun i ↦ ((Nat.choose ((h i).1 + (M - N)) (M - N) : ℕ) : ℝ))
    have hdet_sq : (Matrix.vandermonde (fun i : Fin N ↦ ((h (σ i)).1 : ℝ))).det ^ 2 =
        (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).det ^ 2 := by
      have hsub : Matrix.vandermonde (fun i : Fin N ↦ ((h (σ i)).1 : ℝ)) =
          (Matrix.vandermonde (fun i : Fin N ↦ ((h i).1 : ℝ))).submatrix σ id := by
        ext i j; simp [Matrix.vandermonde]
      rw [hsub, Matrix.det_permute σ, mul_pow]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
    rw [hsum_eq, hprod_eq, hdet_sq]
  have hsym :
      (∑ f : Fin N → Fin (L + N), if Function.Injective f then G f else 0) =
        (N.factorial : ℝ) * ∑ h : { h : Fin N → Fin (L + N) // StrictAnti h }, G h.1 := by
    have hsub_sum : (∑ f : Fin N → Fin (L + N), if Function.Injective f then G f else 0) =
        ∑ f : { f : Fin N → Fin (L + N) // Function.Injective f }, G f.1 := by
      rw [← Finset.sum_filter,
        ← Finset.sum_subtype (Finset.univ.filter Function.Injective) (fun _ ↦ by simp)]
    rw [hsub_sum, ← Fintype.sum_equiv (strictAntiPermEquivInjective N L)
      (fun p ↦ G (p.1.1 ∘ p.2)) (fun f ↦ G f.1) (fun _ ↦ rfl), Fintype.sum_prod_type]
    have hinner : ∀ h : { h : Fin N → Fin (L + N) // StrictAnti h },
        (∑ σ : Equiv.Perm (Fin N), G (h.1 ∘ σ)) = (N.factorial : ℝ) * G h.1 := fun h ↦ by
      simp_rw [hG_perm h.1]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hsum_anti]
  change (1 - q) ^ (M * N) * _ * _ =
    (1 - q) ^ (M * N) / (N.factorial : ℝ) * _ *
      ∑ f : Fin N → Fin (L + N), if Function.Injective f then G f else 0
  rw [hsym]
  have hfac_ne : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have _hq0 := hq0; have _hq1 := hq1
  field_simp [hfac_ne]

end MeixnerIdentity

end ProbabilityTheory
